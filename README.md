# Mini Book Maker

Turns a scanned book PDF into a printable 1:12 mini book. `public/index.html` is the whole app (single file, works offline for uploads).
`server.js` serves it and adds `/fetch?url=` so a pasted link to a PDF (Google Drive, Dropbox, OneDrive/SharePoint, direct) can be loaded.
The proxy allows http(s) on ports 80/443 only, blocks private/internal addresses on every redirect hop, only passes through real PDFs (%PDF), caps size at 300 MB and times out.
Run: `node server.js` (no dependencies). Test: `node test.js`.
