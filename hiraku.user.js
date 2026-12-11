// ==UserScript==
// @name         Reading Glasses
// @namespace    local
// @version      2.4.0
// @description  board reader
// @match        https://*.chess.com/*
// @run-at       document-idle
// @grant        none
// @connect      hiraku-v20-ts.vercel.app
// ==/UserScript==

(function () {
  'use strict';

  const DEPTH = 9;
  const MAX_NODES = 1500000;
  const PM_DEPTH = 6;
  const PM_MAX_NODES = 300000;
  const HIRAKU_API = 'https://hiraku-v20-ts.vercel.app';

  const VAL = { p: 100, n: 320, b: 330, r: 500, q: 900, k: 20000 };
  const PST = {
    p: [0,0,0,0,0,0,0,0, 50,50,50,50,50,50,50,50, 10,10,20,30,30,20,10,10, 5,5,10,25,25,10,5,5, 0,0,0,20,20,0,0,0, 5,-5,-10,0,0,-10,-5,5, 5,10,10,-20,-20,10,10,5, 0,0,0,0,0,0,0,0],
    n: [-50,-40,-30,-30,-30,-30,-40,-50, -40,-20,0,0,0,0,-20,-40, -30,0,10,15,15,10,0,-30, -30,5,15,20,20,15,5,-30, -30,0,15,20,20,15,0,-30, -30,5,10,15,15,10,5,-30, -40,-20,0,5,5,0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50],
    b: [-20,-10,-10,-10,-10,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,10,10,5,0,-10, -10,5,5,10,10,5,5,-10, -10,0,10,10,10,10,0,-10, -10,10,10,10,10,10,10,-10, -10,5,0,0,0,0,5,-10, -20,-10,-10,-10,-10,-10,-10,-20],
    r: [0,0,0,0,0,0,0,0, 5,10,10,10,10,10,10,5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, 0,0,0,5,5,0,0,0],
    q: [-20,-10,-10,-5,-5,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,5,5,5,0,-10, -5,0,5,5,5,5,0,-5, 0,0,5,5,5,5,0,-5, -10,5,5,5,5,5,0,-10, -10,0,5,0,0,0,0,-10, -20,-10,-10,-5,-5,-10,-10,-20],
    k: [-30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -20,-30,-30,-40,-40,-30,-30,-20, -10,-20,-20,-20,-20,-20,-20,-10, 20,20,0,0,0,20,20,20, 20,30,10,0,0,10,30,20]
  };

  const opp = c => (c === 'w' ? 'b' : 'w');
  const boardKey = (b, s, ep, cast) => b.map(x => (x ? x.c + x.p : '.')).join('') + s + (ep ?? '-') + (cast ?? '-');

  function genMoves(state) {
    const { b, side, ep, castle } = state;
    const moves = [];
    const dirs = {
      n: [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]],
      k: [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]],
      b: [[-1,-1],[-1,1],[1,-1],[1,1]],
      r: [[-1,0],[1,0],[0,-1],[0,1]],
      q: [[-1,-1],[-1,1],[1,-1],[1,1],[-1,0],[1,0],[0,-1],[0,1]]
    };
    for (let sq = 0; sq < 64; sq++) {
      const p = b[sq]; if (!p || p.c !== side) continue;
      const r = sq >> 3, f = sq & 7;
      if (p.p === 'p') {
        const dir = side === 'w' ? -1 : 1;
        const start = side === 'w' ? 6 : 1;
        const rankPromo = side === 'w' ? 0 : 7;
        const fwd = sq + dir * 8;
        if (fwd >= 0 && fwd < 64 && !b[fwd]) {
          if ((fwd >> 3) === rankPromo) {
            for (const pr of ['q','r','b','n']) moves.push({ from: sq, to: fwd, promo: pr, cap: false });
          } else {
            moves.push({ from: sq, to: fwd, cap: false });
            if (r === start) {
              const dbl = sq + dir * 16;
              if (!b[dbl]) moves.push({ from: sq, to: dbl, double: true, cap: false });
            }
          }
        }
        for (const df of [-1, 1]) {
          const tf = f + df; if (tf < 0 || tf > 7) continue;
          const t = (r + dir) * 8 + tf; if (t < 0 || t > 63) continue;
          if (b[t] && b[t].c !== side) {
            if ((t >> 3) === rankPromo) {
              for (const pr of ['q','r','b','n']) moves.push({ from: sq, to: t, promo: pr, cap: true, captured: b[t].p });
            } else {
              moves.push({ from: sq, to: t, cap: true, captured: b[t].p });
            }
          } else if (ep === t) {
            moves.push({ from: sq, to: t, cap: true, captured: 'p', ep: true });
          }
        }
      } else {
        for (const [dr, df] of dirs[p.p]) {
          let rr = r + dr, ff = f + df;
          while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
            const t = rr * 8 + ff;
            if (!b[t]) moves.push({ from: sq, to: t, cap: false });
            else {
              if (b[t].c !== side) moves.push({ from: sq, to: t, cap: true, captured: b[t].p });
              break;
            }
            if (p.p === 'n' || p.p === 'k') break;
            rr += dr; ff += df;
          }
        }
      }
    }
    if (castle) {
      if (side === 'w') {
        if (castle.includes('K') && !b[61] && !b[62] && b[60]?.p === 'k' && b[63]?.p === 'r' && !inCheck(b, 'w')) {
          moves.push({ from: 60, to: 62, castle: 'K', cap: false });
        }
        if (castle.includes('Q') && !b[59] && !b[58] && !b[57] && b[60]?.p === 'k' && b[56]?.p === 'r' && !inCheck(b, 'w')) {
          moves.push({ from: 60, to: 58, castle: 'Q', cap: false });
        }
      } else {
        if (castle.includes('k') && !b[5] && !b[6] && b[4]?.p === 'k' && b[7]?.p === 'r' && !inCheck(b, 'b')) {
          moves.push({ from: 4, to: 6, castle: 'k', cap: false });
        }
        if (castle.includes('q') && !b[3] && !b[2] && !b[1] && b[4]?.p === 'k' && b[0]?.p === 'r' && !inCheck(b, 'b')) {
          moves.push({ from: 4, to: 2, castle: 'q', cap: false });
        }
      }
    }
    return moves.filter(m => !inCheck(applyMove(state, m).b, side));
  }

  function inCheck(b, side) {
    let kingSq = -1;
    for (let i = 0; i < 64; i++) if (b[i]?.p === 'k' && b[i].c === side) { kingSq = i; break; }
    if (kingSq < 0) return false;
    const e = opp(side), r = kingSq >> 3, f = kingSq & 7;
    for (const [dr, df] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]) {
      const rr = r + dr, ff = f + df;
      if (rr < 0 || rr > 7 || ff < 0 || ff > 7) continue;
      const p = b[rr * 8 + ff];
      if (p && p.c === e && p.p === 'n') return true;
    }
    const pdir = side === 'w' ? -1 : 1;
    for (const df of [-1, 1]) {
      const rr = r + pdir, ff = f + df;
      if (rr < 0 || rr > 7 || ff < 0 || ff > 7) continue;
      const p = b[rr * 8 + ff];
      if (p && p.c === e && p.p === 'p') return true;
    }
    const slide = [[[-1,0],[1,0],'r'], [[0,-1],[0,1],'r'], [[-1,-1],[1,1],'b'], [[-1,1],[1,-1],'b']];
    for (const [set, , kind] of slide) {
      for (const [dr, df] of set) {
        let rr = r + dr, ff = f + df;
        while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
          const p = b[rr * 8 + ff];
          if (p) { if (p.c === e && (p.p === kind || p.p === 'q')) return true; break; }
          rr += dr; ff += df;
        }
      }
    }
    for (const [dr, df] of [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]]) {
      const rr = r + dr, ff = f + df;
      if (rr < 0 || rr > 7 || ff < 0 || ff > 7) continue;
      const p = b[rr * 8 + ff];
      if (p && p.c === e && p.p === 'k') return true;
    }
    return false;
  }

  function applyMove(state, m) {
    const nb = state.b.slice();
    const p = nb[m.from];
    nb[m.from] = null;
    if (m.ep) nb[m.to + (p.c === 'w' ? 8 : -8)] = null;
    nb[m.to] = m.promo ? { p: m.promo, c: p.c } : { p: p.p, c: p.c };
    if (m.castle) {
      if (m.castle === 'K') { nb[61] = nb[63]; nb[63] = null; }
      if (m.castle === 'Q') { nb[59] = nb[56]; nb[56] = null; }
      if (m.castle === 'k') { nb[5] = nb[7]; nb[7] = null; }
      if (m.castle === 'q') { nb[3] = nb[0]; nb[0] = null; }
    }
    let nEp = null;
    if (m.double) nEp = (m.from + m.to) / 2;
    let nCastle = state.castle || '';
    if (p.p === 'k') nCastle = nCastle.replace(/[KQ]/g, '').replace(/[kq]/g, '');
    if (m.from === 63 || m.to === 63) nCastle = nCastle.replace('K', '');
    if (m.from === 56 || m.to === 56) nCastle = nCastle.replace('Q', '');
    if (m.from === 7  || m.to === 7)  nCastle = nCastle.replace('k', '');
    if (m.from === 0  || m.to === 0)  nCastle = nCastle.replace('q', '');
    return { b: nb, side: opp(p.c), ep: nEp, castle: nCastle };
  }

  function evaluate(state, oppModel) {
    const b = state.b, side = state.side;
    let score = 0;
    for (let sq = 0; sq < 64; sq++) {
      const p = b[sq]; if (!p) continue;
      const idx = p.c === 'w' ? sq : 63 - sq;
      const base = VAL[p.p] + (PST[p.p]?.[idx] || 0);
      score += (p.c === side ? base : -base);
    }
    if (oppModel) score += oppModel.bias(state);
    return score;
  }

  class Engine {
    constructor(depth, maxNodes) {
      this.depth = depth;
      this.maxNodes = maxNodes;
      this.tt = new Map();
      this.killers = [[], [], []];
      this.history = new Map();
      this.nodes = 0;
    }
    moveKey(m) { return m.from + '-' + m.to + (m.promo || ''); }

    search(state, depth, alpha, beta, ply) {
      if (this.nodes > this.maxNodes) return evaluate(state, this.oppModel);
      if (depth === 0) return evaluate(state, this.oppModel);
      this.nodes++;
      const key = boardKey(state.b, state.side, state.ep, state.castle) + '|' + depth;
      const hit = this.tt.get(key);
      if (hit !== undefined) return hit;
      const moves = genMoves(state);
      if (!moves.length) return inCheck(state.b, state.side) ? -30000 + ply : 0;
      const ks = new Set((this.killers[ply] || []).map(m => this.moveKey(m)));
      moves.sort((a, c) => {
        if (a.cap && !c.cap) return -1;
        if (!a.cap && c.cap) return 1;
        if (a.cap && c.cap) return (VAL[c.captured] || 0) - (VAL[a.captured] || 0);
        if (ks.has(this.moveKey(a)) && !ks.has(this.moveKey(c))) return -1;
        return (this.history.get(this.moveKey(c)) || 0) - (this.history.get(this.moveKey(a)) || 0);
      });
      let best = -Infinity;
      for (const m of moves) {
        const child = applyMove(state, m);
        const s = -this.search(child, depth - 1, -beta, -alpha, ply + 1);
        if (s > best) best = s;
        if (s > alpha) alpha = s;
        if (alpha >= beta) {
          if (!m.cap) {
            this.killers[ply] = [m, ...(this.killers[ply] || [])].slice(0, 2);
            this.history.set(this.moveKey(m), (this.history.get(this.moveKey(m)) || 0) + depth * depth);
          }
          break;
        }
      }
      this.tt.set(key, best);
      return best;
    }

    bestMove(state, oppModel) {
      this.oppModel = oppModel;
      this.nodes = 0;
      const root = genMoves(state);
      if (!root.length) return null;
      let alpha = -Infinity;
      let ranked = [];
      for (let d = 1; d <= this.depth; d++) {
        const scores = [];
        for (const m of root) {
          const child = applyMove(state, m);
          const s = -this.search(child, d - 1, -Infinity, -alpha, 1);
          scores.push({ move: m, score: s });
          if (s > alpha) alpha = s;
        }
        scores.sort((a, c) => c.score - a.score);
        ranked = scores;
        alpha = scores[0].score - 50;
      }
      return { top: ranked };
    }
  }

  class OpponentModel {
    constructor() {
      this.w = { tactical: 1.0, endgame: 1.0 };
      this.obs = { times: [], blunders: 0, moves: 0, endgameMoves: 0 };
    }
    observe({ elapsedMs, hisBestScore, ply }) {
      if (elapsedMs > 0 && elapsedMs < 60000) this.obs.times.push(elapsedMs);
      this.obs.moves++;
      if (ply > 60) this.obs.endgameMoves++;
      if (hisBestScore !== undefined && hisBestScore < -150) this.obs.blunders++;
      const n = Math.max(1, this.obs.moves);
      const br = Math.min(0.4, this.obs.blunders / n);
      const eg = this.obs.endgameMoves / n;
      this.w.tactical = 1.0 + br * 0.8;
      this.w.endgame  = 1.0 + (0.6 - eg) * 0.7;
    }
    medianMoveTime() {
      const a = [...this.obs.times].sort((x, y) => x - y);
      return a.length ? a[Math.floor(a.length / 2)] : 1200;
    }
    bias(state) {
      const b = state.b;
      let material = 0;
      for (let i = 0; i < 64; i++) if (b[i]) material += VAL[b[i].p] * (b[i].c === state.side ? 1 : -1);
      let nonPawn = 0;
      for (let i = 0; i < 64; i++) if (b[i] && b[i].p !== 'p' && b[i].p !== 'k') nonPawn++;
      let bonus = 0;
      if (nonPawn <= 6 && material > 100) bonus += 40 * (this.w.endgame - 1);
      if (nonPawn >= 8) bonus += 30 * (this.w.tactical - 1);
      return bonus;
    }
  }

  function thinkTime({ isForced, ply, model }) {
    if (isForced) return 90 + Math.random() * 120;
    if (ply < 10) return 180 + Math.random() * 420;
    const median = model?.medianMoveTime?.() || 1200;
    const base = Math.min(900, median * (0.55 + Math.random() * 1.0));
    const fat = Math.random() < 0.05 ? 900 + Math.random() * 1400 : 0;
    return Math.round(base + fat);
  }
  function maybeDropSecond(scored) {
    if (!scored || scored.length < 3) return scored?.[0];
    const [a, b] = scored;
    if (a.score - b.score > 400 && Math.random() < 0.07) return b;
    return a;
  }
  function humanTap(el) {
    if (!el) return;
    const r = el.getBoundingClientRect();
    const x = r.left + r.width  * (0.35 + Math.random() * 0.30);
    const y = r.top  + r.height * (0.35 + Math.random() * 0.30);
    const base = { bubbles: true, cancelable: true, view: window, button: 0, pointerId: 1, isPrimary: true };
    el.dispatchEvent(new PointerEvent('pointerdown', { ...base, clientX: x, clientY: y, buttons: 1 }));
    el.dispatchEvent(new PointerEvent('pointerup',   { ...base, clientX: x, clientY: y, buttons: 0 }));
    el.dispatchEvent(new MouseEvent('mousedown',     { ...base, clientX: x, clientY: y, buttons: 1 }));
    el.dispatchEvent(new MouseEvent('mouseup',       { ...base, clientX: x, clientY: y, buttons: 0 }));
    el.dispatchEvent(new MouseEvent('click',         { ...base, clientX: x, clientY: y, buttons: 0 }));
  }

  const overlay = {
    svg: null, board: null,
    attach() {
      const board = document.querySelector('.board, wc-board, chess-board, wc-chess-board, .board-layout-chessboard');
      if (!board) return false;
      if (this.board === board && this.svg && this.svg.isConnected && board.contains(this.svg)) return true;
      const cs = getComputedStyle(board);
      if (cs.position === 'static') board.style.position = 'relative';
      let svg = board.querySelector('svg.bot-overlay');
      if (!svg) {
        svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
        svg.setAttribute('class', 'bot-overlay');
        Object.assign(svg.style, { position: 'absolute', inset: '0', width: '100%', height: '100%', pointerEvents: 'none', zIndex: '50' });
        board.insertBefore(svg, board.firstChild);
      }
      this.svg = svg; this.board = board;
      return true;
    },
    isFlipped() {
      const b = this.board; if (!b) return false;
      if (/(^|\s)flipped(\s|$)/.test(b.className || '')) return true;
      if (b.querySelector('.orientation-black')) return true;
      const w = b.closest('.board-layout-chessboard, .board-wrap, .board');
      return w ? /flipped|orientation-black/.test(w.className || '') : false;
    },
    coord(sq) {
      const rect = this.board.getBoundingClientRect();
      const size = rect.width / 8;
      let f = sq & 7, r = sq >> 3;
      if (this.isFlipped()) { f = 7 - f; r = 7 - r; }
      return { x: (f + 0.5) * size, y: (r + 0.5) * size, size };
    },
    clear() { if (this.svg) this.svg.innerHTML = ''; },
    arrow(from, to, color, { dashed = false } = {}) {
      if (!this.attach()) return;
      const f = this.coord(from), t = this.coord(to);
      const ns = 'http://www.w3.org/2000/svg';
      const id = 'ah' + Math.random().toString(36).slice(2, 9);
      const defs = document.createElementNS(ns, 'defs');
      const mk = document.createElementNS(ns, 'marker');
      mk.setAttribute('id', id); mk.setAttribute('markerWidth', '5'); mk.setAttribute('markerHeight', '5');
      mk.setAttribute('refX', '3.5'); mk.setAttribute('refY', '2.5'); mk.setAttribute('orient', 'auto');
      const pg = document.createElementNS(ns, 'polygon');
      pg.setAttribute('points', '0,0 5,2.5 0,5'); pg.setAttribute('fill', color);
      mk.appendChild(pg); defs.appendChild(mk); this.svg.appendChild(defs);
      const dx = t.x - f.x, dy = t.y - f.y, len = Math.hypot(dx, dy) || 1, trim = f.size * 0.42;
      const x2 = t.x - (dx / len) * trim, y2 = t.y - (dy / len) * trim;
      const ln = document.createElementNS(ns, 'line');
      ln.setAttribute('x1', f.x); ln.setAttribute('y1', f.y);
      ln.setAttribute('x2', x2);   ln.setAttribute('y2', y2);
      ln.setAttribute('stroke', color);
      ln.setAttribute('stroke-width', String(Math.max(5, f.size * 0.13)));
      ln.setAttribute('stroke-linecap', 'round');
      ln.setAttribute('marker-end', `url(#${id})`);
      ln.setAttribute('opacity', '0.9');
      if (dashed) ln.setAttribute('stroke-dasharray', '12 9');
      this.svg.appendChild(ln);
    }
  };

  const PIECE_SELECTORS = [
    '.board .piece',
    'wc-board .piece',
    'chess-board .piece',
    'wc-chess-board .piece',
    '[class*="board"] [class*="piece"]'
  ];

  const BOARD_SELECTORS = [
    '.board', 'wc-board', 'chess-board', 'wc-chess-board',
    '[class*="board-layout-chessboard"]'
  ];

  function readPieces() {
    for (const sel of PIECE_SELECTORS) {
      const nodes = document.querySelectorAll(sel);
      if (!nodes.length) continue;
      const b = Array(64).fill(null);
      let n = 0;
      for (const el of nodes) {
        const cl = (el.getAttribute('class') || '').split(/\s+/);
        let sqIdx = -1, pcCode = null;
        for (const c of cl) {
          const two = c.match(/^square-([1-8])([1-8])$/);
          if (two) { sqIdx = (8 - +two[1]) * 8 + (+two[2] - 1); continue; }
          const one = c.match(/^square-(\d+)$/);
          if (one && +one[1] < 64) sqIdx = +one[1];
          const pc = c.match(/^([wb])([prnbqk])$/);
          if (pc) pcCode = pc[1] + pc[2];
        }
        if (sqIdx < 0 && el.parentElement) {
          const pcl = (el.parentElement.getAttribute('class') || '').split(/\s+/);
          for (const c of pcl) {
            const two = c.match(/^square-([1-8])([1-8])$/);
            if (two) { sqIdx = (8 - +two[1]) * 8 + (+two[2] - 1); break; }
            const one = c.match(/^square-(\d+)$/);
            if (one && +one[1] < 64) { sqIdx = +one[1]; break; }
          }
        }
        if (sqIdx >= 0 && sqIdx < 64 && pcCode) {
          b[sqIdx] = { p: pcCode[1], c: pcCode[0] };
          n++;
        }
      }
      if (n >= 8) return b;
    }
    return null;
  }

  function readSide() {
    const sels = [
      '.clock-player-turn',
      '[class*="clock-player-turn"]',
      '[class*="clock"][class*="turn"]'
    ];
    for (const sel of sels) {
      const turn = document.querySelector(sel);
      if (!turn) continue;
      const own = turn.className || '';
      const cl = own + ' ' + [...turn.querySelectorAll('*')].map(x => x.className || '').join(' ');
      if (/clock-white/.test(cl) && !/clock-black/.test(own)) return 'w';
      if (/clock-black/.test(cl) && !/clock-white/.test(own)) return 'b';
    }
    return null;
  }

  function readBoard() {
    const pieces = readPieces();
    if (!pieces) return null;
    const side = readSide() || 'w';
    const ply = document.querySelectorAll('.move-list .node, wc-move-list .node, .vertical-move-list .node, [class*="move-list"] [class*="node"]').length;
    return { state: { b: pieces, side, ep: null, castle: '' }, ply };
  }

  function squareEl(sq) {
    const board = document.querySelector('.board, wc-chess-board');
    if (!board) return null;
    const rect = board.getBoundingClientRect();
    let f = sq & 7, r = sq >> 3;
    if (overlay.isFlipped()) { f = 7 - f; r = 7 - r; }
    const size = rect.width / 8;
    const x = rect.left + (f + 0.5) * size;
    const y = rect.top + (r + 0.5) * size;
    return document.elementFromPoint(x, y);
  }

  function detectOurSide() {
    const bc = document.body.className || '';
    if (/playing-black|orientation-black|black-at-bottom/.test(bc)) return 'b';
    for (const s of BOARD_SELECTORS) {
      const el = document.querySelector(s);
      if (el && /flipped|orientation-black/.test(el.className || '')) return 'b';
    }
    return 'w';
  }

  let us = detectOurSide();
  const model = new OpponentModel();
  const engine = new Engine(DEPTH, MAX_NODES);
  const probe = new Engine(PM_DEPTH, PM_MAX_NODES);

  let lastKey = '';
  let lastPlayTs = 0;
  const PLAY_COOLDOWN = 2000;
  let lastSide = null, sideStart = 0, hisElapsed = 0;
  let premoveTimers = [];
  let ourCastleRights = { K: true, A: true, H: true };
  let lastPly = -1;

  function uciToIdx(uci) {
    const file = uci.charCodeAt(0) - 97;
    const rank = parseInt(uci[1], 10);
    return (8 - rank) * 8 + file;
  }

  async function remoteBestMove(snap) {
    try {
      const r = await fetch(HIRAKU_API + '/move', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({
          board: snap.state.b,
          side: snap.state.side,
          castle: snap.state.castle || '',
          depth: 4,
          max_seconds: 2.0
        })
      });
      if (!r.ok) return null;
      return await r.json();
    } catch (_) { return null; }
  }

  setInterval(tick, 300);

  function tick() {
    const snap = readBoard();
    if (!snap) { overlay.clear(); return; }

    const detectedUs = detectOurSide();
    if (detectedUs !== us) {
      us = detectedUs;
      lastKey = '';
      lastPlayTs = 0;
      lastPly = -1;
      premoveTimers.forEach(clearTimeout);
      premoveTimers = [];
      ourCastleRights = { K: true, A: true, H: true };
    }

    if (lastPly > 0 && snap.ply === 0) {
      ourCastleRights = { K: true, A: true, H: true };
      lastKey = '';
      lastPlayTs = 0;
    }
    lastPly = snap.ply;

    if (snap.state.side !== lastSide) {
      if (lastSide !== null && lastSide !== us) hisElapsed = Date.now() - sideStart;
      lastSide = snap.state.side;
      sideStart = Date.now();
    }

    if (snap.state.side === us) {
      const homeRank = us === 'w' ? 7 : 0;
      const kingSq = homeRank * 8 + 4;
      const rookA = homeRank * 8 + 0;
      const rookH = homeRank * 8 + 7;
      if (snap.state.b[kingSq]?.p !== 'k' || snap.state.b[kingSq]?.c !== us) ourCastleRights.K = false;
      if (snap.state.b[rookA]?.p !== 'r' || snap.state.b[rookA]?.c !== us) ourCastleRights.A = false;
      if (snap.state.b[rookH]?.p !== 'r' || snap.state.b[rookH]?.c !== us) ourCastleRights.H = false;
      let c = '';
      if (ourCastleRights.K) c += us === 'w' ? 'K' : 'k';
      if (ourCastleRights.A) c += us === 'w' ? 'Q' : 'q';
      snap.state.castle = c;

      premoveTimers.forEach(clearTimeout);
      premoveTimers = [];
      if (Date.now() - lastPlayTs < PLAY_COOLDOWN) return;
      lastPlayTs = Date.now();
      overlay.clear();
      playOurTurn(snap);
    } else {
      const key = boardKey(snap.state.b, snap.state.side, snap.state.ep, snap.state.castle);
      if (key === lastKey) return;
      lastKey = key;
      overlay.attach();
      overlay.clear();
      feedModel(snap);
      doPremove(snap);
    }
  }

  function feedModel(snap) {
    probe.oppModel = model;
    const moves = genMoves(snap.state);
    let bestScore = -Infinity;
    for (const m of moves) {
      const child = applyMove(snap.state, m);
      const s = -probe.search(child, 3, -Infinity, Infinity, 1);
      if (s > bestScore) bestScore = s;
    }
    model.observe({ elapsedMs: hisElapsed, hisBestScore: bestScore, ply: snap.ply });
  }

  async function playOurTurn(snap) {
    overlay.clear();
    let chosen;
    const remote = await remoteBestMove(snap);
    if (remote && remote.uci) {
      chosen = { from: uciToIdx(remote.uci.slice(0, 2)), to: uciToIdx(remote.uci.slice(2, 4)) };
    } else {
      const result = engine.bestMove(snap.state, model);
      if (!result || !result.top.length) return;
      chosen = maybeDropSecond(result.top).move;
    }
    overlay.arrow(chosen.from, chosen.to, '#57d06b');
    const legal = genMoves(snap.state);
    const forced = legal.length === 1 ||
      (legal.length === 2 && legal[0].from === legal[1].from && legal[0].to === legal[1].to);
    const t = thinkTime({ isForced: forced, ply: snap.ply, model });
    setTimeout(() => {
      const a = squareEl(chosen.from), b = squareEl(chosen.to);
      if (!a || !b) return;
      humanTap(a);
      setTimeout(() => humanTap(b), 90 + Math.random() * 70);
    }, t);
  }

  function doPremove(snap) {
    probe.oppModel = model;
    const hisBest = probe.bestMove(snap.state, model);
    if (!hisBest || !hisBest.top.length) return;
    const predicted = hisBest.top[0].move;
    const after = applyMove(snap.state, predicted);
    const ours = engine.bestMove(after, model);
    if (!ours || !ours.top.length) return;
    const pm = ours.top[0].move;
    overlay.arrow(pm.from, pm.to, '#f0b040', { dashed: true });
    const a = squareEl(pm.from), b = squareEl(pm.to);
    if (!a || !b) return;
    const t1 = setTimeout(() => {
      if (readSide() === us) return;
      humanTap(a);
      const t2 = setTimeout(() => {
        if (readSide() === us) return;
        humanTap(b);
      }, 100 + Math.random() * 90);
      premoveTimers.push(t2);
    }, 170 + Math.random() * 200);
    premoveTimers.push(t1);
  }

})();
