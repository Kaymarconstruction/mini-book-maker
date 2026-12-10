'use strict';
// Mini Book Maker server: serves the app and a locked-down /fetch?url= proxy for PDF links.
// No dependencies. Safety: http(s) only, ports 80/443 only, private/internal IPs blocked on every hop
// (checked at connect time, so DNS rebinding cannot sneak past), PDF only (%PDF magic), 300 MB cap, timeouts, streamed.
const http = require('http');
const https = require('https');
const dns = require('dns');
const net = require('net');
const fs = require('fs');
const path = require('path');
const {URL} = require('url');

const PORT = +process.env.PORT || 8080;
const MAX_BYTES = 300 * 1024 * 1024;
const MAX_HOPS = 8;
const CONNECT_TIMEOUT_MS = 20000;
const IDLE_TIMEOUT_MS = 30000;
const TOTAL_TIMEOUT_MS = 8 * 60 * 1000;
const MAX_CONCURRENT = 6;
const MAX_HTML_SNIFF = 1024 * 1024;
const UA = 'Mozilla/5.0 (compatible; MiniBookMaker/3.0; +https://github.com/Kaymarconstruction/mini-book-maker)';
const PUBLIC_DIR = path.join(__dirname, 'public');

/* ---------- IP safety ---------- */
function ipv4ToInt(ip) { return ip.split('.').reduce((a, o) => (a * 256 + (+o)), 0); }
const V4_BLOCKS = [
  ['0.0.0.0', 8], ['10.0.0.0', 8], ['100.64.0.0', 10], ['127.0.0.0', 8], ['169.254.0.0', 16], ['172.16.0.0', 12],
  ['192.0.0.0', 24], ['192.0.2.0', 24], ['192.88.99.0', 24], ['192.168.0.0', 16], ['198.18.0.0', 15], ['198.51.100.0', 24],
  ['203.0.113.0', 24], ['224.0.0.0', 4], ['240.0.0.0', 4],
].map(([ip, bits]) => [ipv4ToInt(ip), bits]);
function isPrivateV4(ip) {
  const n = ipv4ToInt(ip);
  if (process.env.TEST_ALLOW_198_18 === '1' && ip.startsWith('198.18.')) return false; // sandbox-only test switch, never set in production
  return V4_BLOCKS.some(([base, bits]) => { const mask = bits === 0 ? 0 : (~0 << (32 - bits)) >>> 0; return ((n & mask) >>> 0) === ((base & mask) >>> 0); });
}
function expandV6(ip) {
  ip = ip.split('%')[0].toLowerCase();
  let tail = null;
  const m = /^(.*:)(\d+\.\d+\.\d+\.\d+)$/.exec(ip);
  if (m) { const p = m[2].split('.').map(Number); ip = m[1] + ((p[0] << 8) | p[1]).toString(16) + ':' + ((p[2] << 8) | p[3]).toString(16); }
  const [a, b] = ip.split('::');
  const A = a ? a.split(':') : [], B = b !== undefined && b !== '' ? b.split(':') : [];
  const fill = ip.includes('::') ? 8 - A.length - B.length : 0;
  const parts = [...A, ...new Array(Math.max(0, fill)).fill('0'), ...B].map(x => parseInt(x || '0', 16));
  return parts.length === 8 ? parts : null;
}
function isPrivateV6(ip) {
  const p = expandV6(ip);
  if (!p) return true;
  const allZeroTo = (n) => p.slice(0, n).every(x => x === 0);
  if (allZeroTo(7) && (p[7] === 0 || p[7] === 1)) return true;                 // :: and ::1
  if (allZeroTo(5) && p[5] === 0xffff) return isPrivateV4(`${p[6] >> 8}.${p[6] & 255}.${p[7] >> 8}.${p[7] & 255}`); // ::ffff:a.b.c.d
  if (allZeroTo(6)) return true;                                                // ::a.b.c.d (deprecated)
  if (p[0] === 0x64 && p[1] === 0xff9b) return isPrivateV4(`${p[6] >> 8}.${p[6] & 255}.${p[7] >> 8}.${p[7] & 255}`); // NAT64
  if ((p[0] & 0xfe00) === 0xfc00) return true;   // fc00::/7 unique local
  if ((p[0] & 0xffc0) === 0xfe80) return true;   // fe80::/10 link local
  if ((p[0] & 0xffc0) === 0xfec0) return true;   // site local
  if ((p[0] & 0xff00) === 0xff00) return true;   // multicast
  if (p[0] === 0x2001 && p[1] === 0x0db8) return true; // documentation
  if (p[0] === 0x2002) return true;              // 6to4 (can embed private v4)
  if (p[0] === 0x2001 && p[1] === 0) return true; // teredo
  return false;
}
function isPrivateIp(ip) { return net.isIPv4(ip) ? isPrivateV4(ip) : net.isIPv6(ip) ? isPrivateV6(ip) : true; }

class UserError extends Error { constructor(msg, status = 400, code = 'bad_request') { super(msg); this.status = status; this.code = code; } }

// DNS lookup used for every connection: resolve, refuse if ANY address is private, connect to the checked address.
function safeLookup(hostname, options, cb) {
  if (typeof options === 'function') { cb = options; options = {}; }
  dns.lookup(hostname, {all: true, verbatim: true}, (err, addrs) => {
    if (err) return cb(err);
    if (!addrs.length) return cb(new Error('no address'));
    for (const a of addrs) if (isPrivateIp(a.address)) return cb(new UserError('That address is not allowed.', 400, 'blocked_address'));
    if (options && options.all) return cb(null, addrs);
    cb(null, addrs[0].address, addrs[0].family);
  });
}

function checkUrl(u) {
  if (u.protocol !== 'http:' && u.protocol !== 'https:') throw new UserError('Only http and https links are allowed.', 400, 'bad_scheme');
  if (u.username || u.password) throw new UserError('Links with a username or password are not allowed.', 400, 'bad_auth');
  const port = u.port ? +u.port : (u.protocol === 'https:' ? 443 : 80);
  if (port !== 80 && port !== 443) throw new UserError('Only the standard web ports (80 and 443) are allowed.', 400, 'bad_port');
  const host = u.hostname.replace(/^\[|\]$/g, '');
  if (!host || host === 'localhost' || host.endsWith('.localhost') || host.endsWith('.local') || host.endsWith('.internal')) throw new UserError('That address is not allowed.', 400, 'blocked_address');
  if (net.isIP(host) && isPrivateIp(host)) throw new UserError('That address is not allowed.', 400, 'blocked_address');
  // numeric tricks like 2130706433 or 0x7f.1 are normalised by URL(); anything left that is all digits/dots is suspicious
  if (/^[\d.x]+$/i.test(host) && !net.isIP(host)) throw new UserError('That address is not allowed.', 400, 'blocked_address');
}

/* ---------- upstream request with cookies, redirects ---------- */
function request(u, jar, signal) {
  return new Promise((resolve, reject) => {
    const lib = u.protocol === 'https:' ? https : http;
    const headers = {'user-agent': UA, 'accept': 'application/pdf,*/*;q=0.5', 'accept-encoding': 'identity', 'accept-language': 'en'};
    const ck = cookieHeader(jar, u); if (ck) headers.cookie = ck;
    const req = lib.request({protocol: u.protocol, hostname: u.hostname.replace(/^\[|\]$/g, ''), port: u.port || (u.protocol === 'https:' ? 443 : 80), path: u.pathname + u.search, method: 'GET', headers, lookup: safeLookup, timeout: CONNECT_TIMEOUT_MS}, resolve);
    req.on('timeout', () => req.destroy(new UserError('The other site took too long to answer.', 504, 'timeout')));
    req.on('error', reject);
    if (signal) signal.addEventListener('abort', () => req.destroy(new Error('aborted')), {once: true});
    req.end();
  });
}
function storeCookies(jar, res, u) {
  const sc = res.headers['set-cookie']; if (!sc) return;
  for (const c of sc) { const [kv] = c.split(';'); const i = kv.indexOf('='); if (i > 0) jar[u.hostname + '|' + kv.slice(0, i).trim()] = kv.slice(i + 1).trim(); }
}
function cookieHeader(jar, u) {
  const parts = [];
  for (const k of Object.keys(jar)) { const [h, name] = k.split('|'); if (u.hostname === h || u.hostname.endsWith('.' + h.replace(/^\./, ''))) parts.push(name + '=' + jar[k]); }
  return parts.join('; ');
}

// Google Drive's "can't scan this file for viruses" page: pull the hidden form out and follow it
function parseDriveConfirm(html, base) {
  const form = /<form[^>]+id="download-form"[^>]*action="([^"]+)"[^>]*>([\s\S]*?)<\/form>/i.exec(html);
  if (form) {
    const u = new URL(form[1].replace(/&amp;/g, '&'), base);
    const re = /<input[^>]+type="hidden"[^>]*>/gi; let m;
    while ((m = re.exec(form[2]))) {
      const n = /name="([^"]+)"/.exec(m[0]), v = /value="([^"]*)"/.exec(m[0]);
      if (n) u.searchParams.set(n[1], v ? v[1].replace(/&amp;/g, '&') : '');
    }
    return u;
  }
  const m2 = /href="(\/uc\?export=download[^"]+)"/i.exec(html);
  if (m2) return new URL(m2[1].replace(/&amp;/g, '&'), base);
  return null;
}
function readLimited(res, limit) {
  return new Promise((resolve, reject) => {
    const chunks = []; let n = 0;
    res.on('data', c => { n += c.length; if (n <= limit) chunks.push(c); });
    res.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    res.on('error', reject);
  });
}

async function openPdf(startUrl, signal) {
  let u = new URL(startUrl); const jar = {};
  let confirmTried = 0;
  for (let hop = 0; hop <= MAX_HOPS; hop++) {
    checkUrl(u);
    const res = await request(u, jar, signal);
    storeCookies(jar, res, u);
    const st = res.statusCode;
    if (st >= 300 && st < 400 && res.headers.location) {
      res.resume();
      u = new URL(res.headers.location, u);
      // OneDrive / SharePoint share pages land on a viewer; ask for the file itself
      if ((/(^|\.)sharepoint\.com$/.test(u.hostname) || u.hostname === 'onedrive.live.com') && !u.searchParams.has('download') && /\/(personal|sites|teams)\//.test(u.pathname) && !/download\.aspx/.test(u.pathname)) u.searchParams.set('download', '1');
      continue;
    }
    if (st === 401 || st === 403) { res.resume(); throw new UserError('The site refused access (HTTP ' + st + '). Make sure the link is shared as “Anyone with the link”.', 403, 'forbidden'); }
    if (st === 404 || st === 410) { res.resume(); throw new UserError('Nothing found at that link (HTTP ' + st + '). Check the link is complete.', 404, 'not_found'); }
    if (st < 200 || st >= 300) { res.resume(); throw new UserError('The other site answered with HTTP ' + st + '.', 502, 'upstream_error'); }
    const ct = String(res.headers['content-type'] || '').toLowerCase();
    if (ct.startsWith('text/html') || ct.startsWith('text/plain') && false) {
      const html = await readLimited(res, MAX_HTML_SNIFF);
      if (/(^|\.)google\.com$/.test(u.hostname) && confirmTried < 2) {
        const nu = parseDriveConfirm(html, u);
        if (nu) { confirmTried++; u = nu; continue; }
      }
      if (/accounts\.google\.com|ServiceLogin|Sign in|sign in to continue|You need access|Request access/i.test(html) || /accounts\.google\.com/.test(u.hostname)) throw new UserError('That file is private. Make sure the link is shared as “Anyone with the link”.', 403, 'private');
      if (/(sharepoint|onedrive|1drv|live\.com)/i.test(u.hostname)) throw new UserError('Could not get a direct download from that OneDrive/SharePoint link. Make sure it is shared as “Anyone with the link”, or download the PDF and upload it instead.', 415, 'not_pdf');
      throw new UserError('That link opens a web page, not a PDF file. Use the direct link to the PDF (or a share link to the file).', 415, 'not_pdf');
    }
    const len = +res.headers['content-length'] || 0;
    if (len > MAX_BYTES) { res.destroy(); throw new UserError(`That file is ${(len / 1048576).toFixed(0)} MB. The limit is 300 MB.`, 413, 'too_big'); }
    return {res, finalUrl: u, ct, len};
  }
  throw new UserError('Too many redirects.', 508, 'redirect_loop');
}

/* ---------- /fetch handler ---------- */
let active = 0;
async function handleFetch(req, res, reqUrl) {
  cors(res);
  if (req.method === 'OPTIONS') { res.writeHead(204); return res.end(); }
  if (req.method !== 'GET' && req.method !== 'HEAD') return json(res, 405, {error: 'GET only'});
  const target = reqUrl.searchParams.get('url');
  if (!target || target.length > 4000) return json(res, 400, {error: 'Missing or too long url.'});
  let tu; try { tu = new URL(target); } catch (e) { return json(res, 400, {error: 'That does not look like a valid link.'}); }
  if (active >= MAX_CONCURRENT) return json(res, 503, {error: 'The helper server is busy. Try again in a minute.'});
  active++;
  const ac = new AbortController();
  const total = setTimeout(() => ac.abort(), TOTAL_TIMEOUT_MS);
  res.on('close', () => { ac.abort(); });
  try {
    checkUrl(tu);
    const {res: up, finalUrl, len} = await openPdf(tu.href, ac.signal);
    // peek at the first bytes: must be a PDF
    const first = await new Promise((resolve, reject) => {
      const bufs = []; let n = 0;
      const onData = (c) => { bufs.push(c); n += c.length; if (n >= 1024 || false) { up.pause(); up.off('data', onData); resolve(Buffer.concat(bufs)); } };
      up.on('data', onData); up.on('end', () => resolve(Buffer.concat(bufs))); up.on('error', reject);
    });
    if (first.subarray(0, 1024).indexOf('%PDF') < 0) { up.destroy(); throw new UserError('That link did not give back a PDF file.', 415, 'not_pdf'); }
    let name = 'book.pdf';
    try { const p = decodeURIComponent(finalUrl.pathname.split('/').pop() || ''); if (/\.pdf$/i.test(p)) name = p.replace(/[^\w.\- ()]/g, '_'); } catch (e) {}
    const hdr = {'content-type': 'application/pdf', 'cache-control': 'no-store', 'x-filename': name, 'content-disposition': `inline; filename="${name}"`};
    if (len) hdr['content-length'] = String(len);
    res.writeHead(200, hdr);
    if (req.method === 'HEAD') { up.destroy(); return res.end(); }
    let sent = 0;
    const idle = () => { up.setTimeout ? up.setTimeout(IDLE_TIMEOUT_MS, () => up.destroy(new Error('idle timeout'))) : 0; };
    idle();
    res.write(first); sent += first.length;
    up.on('data', (c) => {
      sent += c.length;
      if (sent > MAX_BYTES) { up.destroy(); res.destroy(); return; }
      if (!res.write(c)) { up.pause(); res.once('drain', () => up.resume()); }
    });
    up.on('end', () => res.end());
    up.on('error', () => res.destroy());
    up.on('close', () => { clearTimeout(total); });
    up.resume();
  } catch (e) {
    if (!res.headersSent) {
      const status = e.status || 502;
      const msg = e instanceof UserError ? e.message : (e.code === 'ENOTFOUND' ? 'Could not find that website. Check the link.' : (e.code === 'ECONNREFUSED' || e.code === 'ECONNRESET' ? 'Could not connect to that website.' : (e.message === 'aborted' ? 'Cancelled.' : 'Could not fetch that link: ' + (e.code || e.message))));
      json(res, status, {error: msg, code: e.code || 'fetch_failed'});
    } else res.destroy();
  } finally { active--; clearTimeout(total); }
}

function cors(res) {
  res.setHeader('access-control-allow-origin', '*');
  res.setHeader('access-control-allow-methods', 'GET, HEAD, OPTIONS');
  res.setHeader('access-control-expose-headers', 'content-length, x-filename');
}
function json(res, status, obj) {
  const b = JSON.stringify(obj);
  res.writeHead(status, {'content-type': 'application/json; charset=utf-8', 'content-length': Buffer.byteLength(b), 'cache-control': 'no-store'});
  res.end(b);
}

/* ---------- static ---------- */
const MIME = {'.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.ico': 'image/x-icon', '.txt': 'text/plain'};
function serveStatic(req, res, pathname) {
  let rel = pathname === '/' ? '/index.html' : pathname;
  if (rel === '/Mini-Book-Maker.html') rel = '/index.html';
  const file = path.normalize(path.join(PUBLIC_DIR, rel));
  if (!file.startsWith(PUBLIC_DIR + path.sep)) { res.writeHead(403); return res.end('Forbidden'); }
  fs.stat(file, (err, st) => {
    if (err || !st.isFile()) { res.writeHead(404, {'content-type': 'text/plain'}); return res.end('Not found'); }
    const headers = {'content-type': MIME[path.extname(file)] || 'application/octet-stream', 'content-length': st.size, 'cache-control': 'no-cache'};
    if (path.basename(file) === 'Mini-Book-Maker-v3.html') headers['content-disposition'] = 'attachment; filename="Mini-Book-Maker-v3.html"';
    res.writeHead(200, headers);
    if (req.method === 'HEAD') return res.end();
    fs.createReadStream(file).pipe(res);
  });
}

const server = http.createServer((req, res) => {
  let u; try { u = new URL(req.url, 'http://x'); } catch (e) { res.writeHead(400); return res.end(); }
  if (u.pathname === '/fetch') return handleFetch(req, res, u);
  if (u.pathname === '/health') { cors(res); return json(res, 200, {ok: true, active}); }
  if (req.method !== 'GET' && req.method !== 'HEAD') { res.writeHead(405); return res.end(); }
  serveStatic(req, res, u.pathname);
});
server.headersTimeout = 20000;
server.keepAliveTimeout = 5000;
if (require.main === module) server.listen(PORT, '0.0.0.0', () => console.log('Mini Book Maker listening on', PORT));
module.exports = {server, isPrivateIp, checkUrl, parseDriveConfirm};
