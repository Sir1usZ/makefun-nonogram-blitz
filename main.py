import posix

REV8 = [0] * 256
for _i in range(1, 256):
    REV8[_i] = (REV8[_i >> 1] >> 1) | ((_i & 1) << 7)


def solve_line_dp(L, full, K, clues, tot, uniq_w, rsh, c1, c0):
    if c1 & c0:
        return None
    if K == 0:
        return None if c1 else (0, full)
    n1 = c1.bit_count()
    if n1 > tot:
        return None
    p1 = full ^ c0
    np1 = p1.bit_count()
    if np1 < tot:
        return None
    if n1 == tot or np1 == tot:
        x = c1 if n1 == tot else p1
        y0 = x
        for k in range(K):
            if not x:
                return None
            y = x >> ((x & -x).bit_length() - 1)
            rl = (~y & -~y).bit_length() - 1
            if rl != clues[k]:
                return None
            x = y >> rl
        return None if x else (y0, full ^ y0)

    if K == 1:
        w = clues[0]
        if w == 1:
            sm0 = c0
        elif w == 2:
            sm0 = c0 | (c0 >> 1)
        elif w == 3:
            sm0 = c0 | (c0 >> 1) | (c0 >> 2)
        elif w == 4:
            s2 = c0 | (c0 >> 1)
            sm0 = s2 | (s2 >> 2)
        else:
            sm0, rem, sh = c0, w - 1, 1
            while rem:
                st = sh if rem >= sh else rem
                sm0 |= sm0 >> st
                rem -= st
                sh <<= 1
        v = ((1 << (L - w + 1)) - 1) & ~sm0
        if c1:
            lo_c1 = (c1 & -c1).bit_length() - 1
            hi_c1 = c1.bit_length() - 1
            min_p = hi_c1 - w + 1
            if min_p < 0:
                min_p = 0
            if min_p > lo_c1:
                return None
            v &= ((1 << (lo_c1 - min_p + 1)) - 1) << min_p
        if not v:
            return None
        if w == 1:
            can1 = v
        elif w == 2:
            can1 = v | (v << 1)
        elif w == 3:
            can1 = v | (v << 1) | (v << 2)
        elif w == 4:
            s2 = v | (v << 1)
            can1 = s2 | (s2 << 2)
        else:
            can1, rem, sh = v, w - 1, 1
            while rem:
                st = sh if rem >= sh else rem
                can1 |= can1 << st
                rem -= st
                sh <<= 1
        p_lo = (v & -v).bit_length() - 1
        p_hi = v.bit_length() - 1
        nc1 = (((1 << (p_lo + w - p_hi)) - 1) << p_hi) if p_lo + w > p_hi else 0
        nc0 = full ^ can1
        return None if (nc1 & nc0) else (nc1, nc0)

    r8 = REV8
    free = full ^ c1
    c1_l1 = c1 << 1
    vc = {}
    for w in uniq_w:
        if w == 1:
            sm0 = c0
        elif w == 2:
            sm0 = c0 | (c0 >> 1)
        elif w == 3:
            sm0 = c0 | (c0 >> 1) | (c0 >> 2)
        elif w == 4:
            s2 = c0 | (c0 >> 1)
            sm0 = s2 | (s2 >> 2)
        else:
            sm0, rem, sh = c0, w - 1, 1
            while rem:
                st = sh if rem >= sh else rem
                sm0 |= sm0 >> st
                rem -= st
                sh <<= 1
        vc[w] = ((1 << (L - w + 1)) - 1) & ~sm0 & ~c1_l1 & ~(c1 >> w)

    fwd = [0] * K
    f = vc[clues[0]] & ((((c1 & -c1) << 1) - 1) if c1 else full)
    if not f:
        return None
    fwd[0] = f
    for k in range(1, K):
        S = (f << (clues[k - 1] + 1)) & full
        if not S:
            return None
        f = ((((free + (S & free)) ^ free) | S) & full) & vc[clues[k]]
        if not f:
            return None
        fwd[k] = f

    c1_r = ((r8[c1 & 255] << 17) | (r8[(c1 >> 8) & 255] << 9) | (r8[(c1 >> 16) & 255] << 1) | (c1 >> 24)) >> rsh
    free_r = full ^ c1_r
    vrc = {}
    for w in uniq_w:
        vw = vc[w]
        vrc[w] = (((r8[vw & 255] << 17) | (r8[(vw >> 8) & 255] << 9) | (r8[(vw >> 16) & 255] << 1) | (vw >> 24)) >> rsh) >> (w - 1)

    bwd_r = [0] * K
    wl = clues[K - 1]
    b = vrc[wl] & ((((c1_r & -c1_r) << 1) - 1) if c1_r else full)
    if not b:
        return None
    bwd_r[K - 1] = b
    for k in range(K - 2, -1, -1):
        S = (b << (clues[k + 1] + 1)) & full
        if not S:
            return None
        b = ((((free_r + (S & free_r)) ^ free_r) | S) & full) & vrc[clues[k]]
        if not b:
            return None
        bwd_r[k] = b

    valid = [0] * K
    can1 = 0
    for k in range(K):
        w = clues[k]
        bk = bwd_r[k]
        vk = fwd[k] & ((((r8[bk & 255] << 17) | (r8[(bk >> 8) & 255] << 9) | (r8[(bk >> 16) & 255] << 1) | (bk >> 24)) >> rsh) >> (w - 1))
        if not vk:
            return None
        valid[k] = vk
        if w == 1:
            can1 |= vk
        elif w == 2:
            can1 |= vk | (vk << 1)
        elif w == 3:
            can1 |= vk | (vk << 1) | (vk << 2)
        elif w == 4:
            s2 = vk | (vk << 1)
            can1 |= s2 | (s2 << 2)
        else:
            r, rem, sh = vk, w - 1, 1
            while rem:
                st = sh if rem >= sh else rem
                r |= r << st
                rem -= st
                sh <<= 1
            can1 |= r

    can0 = (1 << (valid[0].bit_length() - 1)) - 1
    vl = valid[K - 1]
    me = (vl & -vl).bit_length() - 1 + wl
    if me < L:
        can0 |= full ^ ((1 << me) - 1)

    for k in range(1, K):
        E = (valid[k - 1] << clues[k - 1]) & free
        rh = (((free + E) ^ free) | E) & free
        x = (valid[k] >> 1) & free
        Br = ((r8[x & 255] << 17) | (r8[(x >> 8) & 255] << 9) | (r8[(x >> 16) & 255] << 1) | (x >> 24)) >> rsh
        y = (((free_r + Br) ^ free_r) | Br) & free_r
        can0 |= rh & (((r8[y & 255] << 17) | (r8[(y >> 8) & 255] << 9) | (r8[(y >> 16) & 255] << 1) | (y >> 24)) >> rsh)

    nc1, nc0 = full ^ can0, full ^ can1
    return None if (nc1 & nc0) else (nc1, nc0)


def build_dom(L, clues, uniq_w, c1, c0, limit=8192):
    K = len(clues)
    if K == 0:
        return (0,) if c1 else None
    full = (1 << L) - 1
    unk = full ^ (c1 | c0)
    if not unk:
        return None
    if K == 1:
        w = clues[0]
        if w == 1:
            sm0 = c0
        elif w == 2:
            sm0 = c0 | (c0 >> 1)
        elif w == 3:
            sm0 = c0 | (c0 >> 1) | (c0 >> 2)
        elif w == 4:
            s2 = c0 | (c0 >> 1)
            sm0 = s2 | (s2 >> 2)
        else:
            sm0, rem, sh = c0, w - 1, 1
            while rem:
                st = sh if rem >= sh else rem
                sm0 |= sm0 >> st
                rem -= st
                sh <<= 1
        v = ((1 << (L - w + 1)) - 1) & ~sm0
        if c1:
            lo_c1 = (c1 & -c1).bit_length() - 1
            hi_c1 = c1.bit_length() - 1
            min_p = hi_c1 - w + 1
            if min_p < 0:
                min_p = 0
            if min_p > lo_c1:
                return (0,)
            v &= ((1 << (lo_c1 - min_p + 1)) - 1) << min_p
        if not v:
            return (0,)
        M = v.bit_count()
        all_m = (1 << M) - 1
        h1 = [0] * (L + 1)
        h0 = [0] * (L + 1)
        bit = 1
        while v:
            bt = v & -v
            v ^= bt
            p = bt.bit_length()
            for q in range(p, p + w):
                h1[q] |= bit
            bit <<= 1
        u = unk
        while u:
            bt = u & -u
            u ^= bt
            q = bt.bit_length()
            h0[q] = all_m ^ h1[q]
        return (M, h1, h0)

    c1_l1 = c1 << 1
    vc = {}
    for w in uniq_w:
        if w == 1:
            sm0 = c0
        elif w == 2:
            sm0 = c0 | (c0 >> 1)
        elif w == 3:
            sm0 = c0 | (c0 >> 1) | (c0 >> 2)
        elif w == 4:
            s2 = c0 | (c0 >> 1)
            sm0 = s2 | (s2 >> 2)
        else:
            sm0, rem, sh = c0, w - 1, 1
            while rem:
                st = sh if rem >= sh else rem
                sm0 |= sm0 >> st
                rem -= st
                sh <<= 1
        vc[w] = ((1 << (L - w + 1)) - 1) & ~sm0 & ~c1_l1 & ~(c1 >> w)

    free = full ^ c1
    reach = [0] * (K + 1)
    reach[0] = 1
    fwd_puts = [0] * K
    for k in range(K):
        rk = reach[k]
        vis = (((free + (rk & free)) ^ free) | rk) & full
        vp = vis & vc[clues[k]]
        if not vp:
            return (0,)
        fwd_puts[k] = vp
        reach[k + 1] = vp << (clues[k] + 1)

    cnt = [[0] * (L + 2) for _ in range(K + 1)]
    cK = cnt[K]
    for p in range(c1.bit_length(), L + 2):
        cK[p] = 1
    put_ok = [0] * K
    for k in range(K - 1, -1, -1):
        w = clues[k]
        vp = fwd_puts[k]
        rk = reach[k]
        lo_p = (rk & -rk).bit_length() - 1
        hi_p = vp.bit_length() - 1
        row = cnt[k]
        nxt = cnt[k + 1]
        pok = 0
        for p in range(hi_p, lo_p - 1, -1):
            tot = 0 if ((c1 >> p) & 1) else row[p + 1]
            if (vp >> p) & 1:
                cp = nxt[p + w + 1]
                if cp:
                    tot += cp
                    pok |= 1 << p
            row[p] = tot
        if not pok:
            return (0,)
        put_ok[k] = pok

    M = cnt[0][0]
    if M == 0:
        return (0,)
    if M > limit:
        return None

    unk_cols = []
    u = unk
    while u:
        bt = u & -u
        u ^= bt
        unk_cols.append(bt.bit_length() - 1)
    U = len(unk_cols)
    first_u = [U] * (L + 2)
    ui = 0
    for p in range(L + 2):
        while ui < U and unk_cols[ui] < p:
            ui += 1
        first_u[p] = ui

    w = clues[K - 1]
    pok = put_ok[K - 1]
    rk = reach[K - 1]
    lo_p = (rk & -rk).bit_length() - 1
    hi_p = pok.bit_length() - 1
    row_cnt = cnt[K - 1]
    cur = None
    cur_shared = True
    nxt_map = {}
    for p in range(hi_p, lo_p - 1, -1):
        c_skip = 0 if ((c1 >> p) & 1) else row_cnt[p + 1]
        if (pok >> p) & 1:
            su = first_u[p]
            eu = first_u[p + w]
            if c_skip:
                if cur_shared:
                    cur = cur[:]
                    cur_shared = False
                bit = 1 << c_skip
                for idx in range(su, eu):
                    cur[idx] |= bit
            else:
                cur = [0] * U
                cur_shared = False
                for idx in range(su, eu):
                    cur[idx] = 1
        elif not c_skip:
            cur = None
            cur_shared = True
        if (rk >> p) & 1:
            nxt_map[p] = cur
            cur_shared = True

    for k in range(K - 2, -1, -1):
        w = clues[k]
        pok = put_ok[k]
        rk = reach[k]
        lo_p = (rk & -rk).bit_length() - 1
        hi_p = pok.bit_length() - 1
        row_cnt = cnt[k]
        nxt_cnt = cnt[k + 1]
        cur = None
        cur_shared = True
        cur_map = {} if k > 0 else None
        for p in range(hi_p, lo_p - 1, -1):
            c_skip = 0 if ((c1 >> p) & 1) else row_cnt[p + 1]
            if (pok >> p) & 1:
                pw = p + w
                c_put = nxt_cnt[pw + 1]
                su = first_u[p]
                eu = first_u[pw]
                hp = nxt_map[pw + 1]
                if c_skip:
                    if cur_shared:
                        cur = cur[:]
                        cur_shared = False
                    if su < eu:
                        ones_put = ((1 << c_put) - 1) << c_skip
                        for idx in range(su, eu):
                            cur[idx] |= ones_put
                    for idx in range(eu, U):
                        v = hp[idx]
                        if v:
                            cur[idx] |= v << c_skip
                else:
                    cur = hp[:]
                    cur_shared = False
                    if su < eu:
                        ones_put = (1 << c_put) - 1
                        for idx in range(su, eu):
                            cur[idx] = ones_put
            elif not c_skip:
                cur = None
                cur_shared = True
            if k > 0 and ((rk >> p) & 1):
                cur_map[p] = cur
                cur_shared = True
        nxt_map = cur_map

    u_h1 = cur
    all_m = (1 << M) - 1
    h1 = [0] * (L + 1)
    h0 = [0] * (L + 1)
    for idx in range(U):
        pos1 = unk_cols[idx] + 1
        x = u_h1[idx]
        h1[pos1] = x
        h0[pos1] = all_m ^ x
    return (M, h1, h0)


def solve_nonogram(R, C, rc, cc):
    r_full = (1 << C) - 1
    c_full = (1 << R) - 1
    m0 = [None] + [(C, r_full, len(cl), cl, sum(cl), tuple(set(cl)), 25 - C) for cl in rc]
    m1 = [None] + [(R, c_full, len(cl), cl, sum(cl), tuple(set(cl)), 25 - R) for cl in cc]
    r1 = [0] * (R + 1)
    r0 = [0] * (R + 1)
    c1 = [0] * (C + 1)
    c0 = [0] * (C + 1)

    q0 = (1 << R) - 1
    q1 = (1 << C) - 1
    while q0 or q1:
        while q0:
            lb = q0 & -q0
            q0 ^= lb
            i = lb.bit_length()
            res = solve_line_dp(*m0[i], r1[i], r0[i])
            if res is None:
                return None
            n1, n0 = res
            d1, d0 = n1 ^ r1[i], n0 ^ r0[i]
            if d1 or d0:
                r1[i], r0[i] = n1, n0
                while d1:
                    bt = d1 & -d1
                    d1 ^= bt
                    j = bt.bit_length()
                    if c0[j] & lb:
                        return None
                    c1[j] |= lb
                    q1 |= bt
                while d0:
                    bt = d0 & -d0
                    d0 ^= bt
                    j = bt.bit_length()
                    if c1[j] & lb:
                        return None
                    c0[j] |= lb
                    q1 |= bt
        while q1:
            lb = q1 & -q1
            q1 ^= lb
            i = lb.bit_length()
            res = solve_line_dp(*m1[i], c1[i], c0[i])
            if res is None:
                return None
            n1, n0 = res
            d1, d0 = n1 ^ c1[i], n0 ^ c0[i]
            if d1 or d0:
                c1[i], c0[i] = n1, n0
                while d1:
                    bt = d1 & -d1
                    d1 ^= bt
                    j = bt.bit_length()
                    if r0[j] & lb:
                        return None
                    r1[j] |= lb
                    q0 |= bt
                while d0:
                    bt = d0 & -d0
                    d0 ^= bt
                    j = bt.bit_length()
                    if r1[j] & lb:
                        return None
                    r0[j] |= lb
                    q0 |= bt

    open_r0 = 0
    for r in range(1, R + 1):
        if (r1[r] | r0[r]) != r_full:
            open_r0 |= 1 << (r - 1)
    if not open_r0:
        return r1[1:]
    open_c0 = 0
    for c in range(1, C + 1):
        if (c1[c] | c0[c]) != c_full:
            open_c0 |= 1 << (c - 1)

    r_h1 = [None] * (R + 1)
    r_alive = [0] * (R + 1)
    c_h1 = [None] * (C + 1)
    c_alive = [0] * (C + 1)
    r_h1_t = [[0] * (R + 1) for _ in range(C + 1)]
    r_h0_t = [[0] * (R + 1) for _ in range(C + 1)]
    c_h1_t = [[0] * (C + 1) for _ in range(R + 1)]
    c_h0_t = [[0] * (C + 1) for _ in range(R + 1)]
    f0 = 0
    f1 = 0

    m = open_r0
    while m:
        lb = m & -m
        m ^= lb
        r = lb.bit_length()
        d = build_dom(C, rc[r - 1], m0[r][5], r1[r], r0[r])
        if d is not None:
            if d[0] == 0:
                return None
            dh1, dh0 = d[1], d[2]
            r_h1[r] = dh1
            r_alive[r] = (1 << d[0]) - 1
            f0 |= lb
            u = r_full ^ (r1[r] | r0[r])
            while u:
                bt = u & -u
                u ^= bt
                c = bt.bit_length()
                r_h1_t[c][r] = dh1[c]
                r_h0_t[c][r] = dh0[c]

    m = open_c0
    while m:
        lb = m & -m
        m ^= lb
        c = lb.bit_length()
        d = build_dom(R, cc[c - 1], m1[c][5], c1[c], c0[c])
        if d is not None:
            if d[0] == 0:
                return None
            dh1, dh0 = d[1], d[2]
            c_h1[c] = dh1
            c_alive[c] = (1 << d[0]) - 1
            f1 |= lb
            u = c_full ^ (c1[c] | c0[c])
            while u:
                bt = u & -u
                u ^= bt
                r = bt.bit_length()
                c_h1_t[r][c] = dh1[r]
                c_h0_t[r][c] = dh0[r]

    alc0 = [{} for _ in range(R + 1)]
    alc1 = [{} for _ in range(C + 1)]
    dpc0 = [{} for _ in range(R + 1)]
    dpc1 = [{} for _ in range(C + 1)]

    def propagate(r1, r0, c1, c0, r_alive, c_alive, qs0, qs1):
        while qs0 or qs1:
            fq0 = qs0 & f0
            fq1 = qs1 & f1
            if fq0 or fq1:
                qs0 ^= fq0
                qs1 ^= fq1
                while fq0 or fq1:
                    while fq0:
                        lb = fq0 & -fq0
                        fq0 ^= lb
                        i = lb.bit_length()
                        a1, a0 = r1[i], r0[i]
                        known = a1 | a0
                        if known == r_full:
                            continue
                        al = r_alive[i]
                        cache = alc0[i]
                        res = cache.get(al)
                        if res is None:
                            n1, n0 = a1, a0
                            u = r_full ^ known
                            dh1 = r_h1[i]
                            while u:
                                bt = u & -u
                                u ^= bt
                                x = al & dh1[bt.bit_length()]
                                if not x:
                                    n0 |= bt
                                elif x == al:
                                    n1 |= bt
                            cache[al] = (n1 << 25) | n0
                        else:
                            n1 = res >> 25
                            n0 = res & 33554431
                        d1 = n1 & ~a1
                        d0 = n0 & ~a0
                        if d1 or d0:
                            r1[i] = a1 | d1
                            r0[i] = a0 | d0
                            if d1:
                                h1_i = c_h1_t[i]
                                while d1:
                                    bt = d1 & -d1
                                    d1 ^= bt
                                    j = bt.bit_length()
                                    mv = h1_i[j]
                                    if mv:
                                        old = c_alive[j]
                                        oal = old & mv
                                        if not oal:
                                            return False
                                        v1 = c1[j] | lb
                                        c1[j] = v1
                                        if oal != old:
                                            c_alive[j] = oal
                                            if (v1 | c0[j]) != c_full:
                                                fq1 |= bt
                                    else:
                                        if c0[j] & lb:
                                            return False
                                        c1[j] |= lb
                                        qs1 |= bt
                            if d0:
                                h0_i = c_h0_t[i]
                                while d0:
                                    bt = d0 & -d0
                                    d0 ^= bt
                                    j = bt.bit_length()
                                    mv = h0_i[j]
                                    if mv:
                                        old = c_alive[j]
                                        oal = old & mv
                                        if not oal:
                                            return False
                                        v0 = c0[j] | lb
                                        c0[j] = v0
                                        if oal != old:
                                            c_alive[j] = oal
                                            if (c1[j] | v0) != c_full:
                                                fq1 |= bt
                                    else:
                                        if c1[j] & lb:
                                            return False
                                        c0[j] |= lb
                                        qs1 |= bt
                    while fq1:
                        lb = fq1 & -fq1
                        fq1 ^= lb
                        i = lb.bit_length()
                        a1, a0 = c1[i], c0[i]
                        known = a1 | a0
                        if known == c_full:
                            continue
                        al = c_alive[i]
                        cache = alc1[i]
                        res = cache.get(al)
                        if res is None:
                            n1, n0 = a1, a0
                            u = c_full ^ known
                            dh1 = c_h1[i]
                            while u:
                                bt = u & -u
                                u ^= bt
                                x = al & dh1[bt.bit_length()]
                                if not x:
                                    n0 |= bt
                                elif x == al:
                                    n1 |= bt
                            cache[al] = (n1 << 25) | n0
                        else:
                            n1 = res >> 25
                            n0 = res & 33554431
                        d1 = n1 & ~a1
                        d0 = n0 & ~a0
                        if d1 or d0:
                            c1[i] = a1 | d1
                            c0[i] = a0 | d0
                            if d1:
                                h1_i = r_h1_t[i]
                                while d1:
                                    bt = d1 & -d1
                                    d1 ^= bt
                                    j = bt.bit_length()
                                    mv = h1_i[j]
                                    if mv:
                                        old = r_alive[j]
                                        oal = old & mv
                                        if not oal:
                                            return False
                                        v1 = r1[j] | lb
                                        r1[j] = v1
                                        if oal != old:
                                            r_alive[j] = oal
                                            if (v1 | r0[j]) != r_full:
                                                fq0 |= bt
                                    else:
                                        if r0[j] & lb:
                                            return False
                                        r1[j] |= lb
                                        qs0 |= bt
                            if d0:
                                h0_i = r_h0_t[i]
                                while d0:
                                    bt = d0 & -d0
                                    d0 ^= bt
                                    j = bt.bit_length()
                                    mv = h0_i[j]
                                    if mv:
                                        old = r_alive[j]
                                        oal = old & mv
                                        if not oal:
                                            return False
                                        v0 = r0[j] | lb
                                        r0[j] = v0
                                        if oal != old:
                                            r_alive[j] = oal
                                            if (r1[j] | v0) != r_full:
                                                fq0 |= bt
                                    else:
                                        if r1[j] & lb:
                                            return False
                                        r0[j] |= lb
                                        qs0 |= bt
                continue

            if qs0:
                lb = qs0 & -qs0
                qs0 ^= lb
                i = lb.bit_length()
                a1, a0 = r1[i], r0[i]
                cache = dpc0[i]
                key = (a1 << 25) | a0
                res = cache.get(key)
                if res is None:
                    res = solve_line_dp(*m0[i], a1, a0)
                    if res is None:
                        return False
                    cache[key] = res
                n1, n0 = res
                d1, d0 = n1 ^ a1, n0 ^ a0
                if d1 or d0:
                    r1[i], r0[i] = n1, n0
                    if d1:
                        h1_i = c_h1_t[i]
                        while d1:
                            bt = d1 & -d1
                            d1 ^= bt
                            j = bt.bit_length()
                            mv = h1_i[j]
                            if mv:
                                oal = c_alive[j] & mv
                                if not oal:
                                    return False
                                c_alive[j] = oal
                            elif c0[j] & lb:
                                return False
                            c1[j] |= lb
                            qs1 |= bt
                    if d0:
                        h0_i = c_h0_t[i]
                        while d0:
                            bt = d0 & -d0
                            d0 ^= bt
                            j = bt.bit_length()
                            mv = h0_i[j]
                            if mv:
                                oal = c_alive[j] & mv
                                if not oal:
                                    return False
                                c_alive[j] = oal
                            elif c1[j] & lb:
                                return False
                            c0[j] |= lb
                            qs1 |= bt
            else:
                lb = qs1 & -qs1
                qs1 ^= lb
                i = lb.bit_length()
                a1, a0 = c1[i], c0[i]
                cache = dpc1[i]
                key = (a1 << 25) | a0
                res = cache.get(key)
                if res is None:
                    res = solve_line_dp(*m1[i], a1, a0)
                    if res is None:
                        return False
                    cache[key] = res
                n1, n0 = res
                d1, d0 = n1 ^ a1, n0 ^ a0
                if d1 or d0:
                    c1[i], c0[i] = n1, n0
                    if d1:
                        h1_i = r_h1_t[i]
                        while d1:
                            bt = d1 & -d1
                            d1 ^= bt
                            j = bt.bit_length()
                            mv = h1_i[j]
                            if mv:
                                oal = r_alive[j] & mv
                                if not oal:
                                    return False
                                r_alive[j] = oal
                            elif r0[j] & lb:
                                return False
                            r1[j] |= lb
                            qs0 |= bt
                    if d0:
                        h0_i = r_h0_t[i]
                        while d0:
                            bt = d0 & -d0
                            d0 ^= bt
                            j = bt.bit_length()
                            mv = h0_i[j]
                            if mv:
                                oal = r_alive[j] & mv
                                if not oal:
                                    return False
                                r_alive[j] = oal
                            elif r1[j] & lb:
                                return False
                            r0[j] |= lb
                            qs0 |= bt
        return True

    def dfs(r1, r0, c1, c0, r_alive, c_alive, open_r, open_c):
        br = bc = 0
        best_u = 100
        m = open_r
        while m:
            lb = m & -m
            m ^= lb
            r = lb.bit_length()
            unk = r_full ^ (r1[r] | r0[r])
            if not unk:
                open_r ^= lb
            else:
                u = unk.bit_count()
                if u < best_u:
                    best_u = u
                    br = r
                    bc = (unk & -unk).bit_length()
                    if u == 2:
                        break
        if best_u > 2:
            m = open_c
            while m:
                lb = m & -m
                m ^= lb
                c = lb.bit_length()
                unk = c_full ^ (c1[c] | c0[c])
                if not unk:
                    open_c ^= lb
                else:
                    u = unk.bit_count()
                    if u < best_u:
                        best_u = u
                        bc = c
                        br = (unk & -unk).bit_length()
                        if u == 2:
                            break
        if not br:
            return r1[1:]

        rbit = 1 << (br - 1)
        cbit = 1 << (bc - 1)
        mr1 = r_h1_t[bc][br]
        mc1 = c_h1_t[br][bc]
        ok = True
        if mr1:
            ral_new = r_alive[br] & mr1
            if not ral_new:
                ok = False
        if ok and mc1:
            cal_new = c_alive[bc] & mc1
            if not cal_new:
                ok = False
        if ok:
            r1c = r1[:]
            r0c = r0[:]
            c1c = c1[:]
            c0c = c0[:]
            rac = r_alive[:]
            cac = c_alive[:]
            r1c[br] |= cbit
            c1c[bc] |= rbit
            if mr1:
                rac[br] = ral_new
            if mc1:
                cac[bc] = cal_new
            if propagate(r1c, r0c, c1c, c0c, rac, cac, rbit, cbit):
                ans = dfs(r1c, r0c, c1c, c0c, rac, cac, open_r, open_c)
                if ans is not None:
                    return ans

        mr0 = r_h0_t[bc][br]
        if mr0:
            al = r_alive[br] & mr0
            if not al:
                return None
            r_alive[br] = al
        mc0 = c_h0_t[br][bc]
        if mc0:
            al = c_alive[bc] & mc0
            if not al:
                return None
            c_alive[bc] = al
        r0[br] |= cbit
        c0[bc] |= rbit
        if propagate(r1, r0, c1, c0, r_alive, c_alive, rbit, cbit):
            return dfs(r1, r0, c1, c0, r_alive, c_alive, open_r, open_c)
        return None

    return dfs(r1, r0, c1, c0, r_alive, c_alive, open_r0, open_c0)


def main():
    env = posix.environ
    in_d = env.get(b"MAKEFUN_INPUT_DIR", b"/input")
    out_d = env.get(b"MAKEFUN_OUTPUT_DIR", b"/output")
    fn = next(f for f in posix.listdir(in_d) if f.endswith(b".in"))
    fd = posix.open(in_d + b"/" + fn, 0)
    raw = posix.read(fd, 65536)
    posix.close(fd)

    lines = raw.splitlines()
    p0 = lines[0].split()
    R, C = int(p0[0]), int(p0[1])
    rc = [() if ln == b"0" else tuple(int(x) for x in ln.split() if x != b"0") for ln in lines[1 : 1 + R]]
    cc = [() if ln == b"0" else tuple(int(x) for x in ln.split() if x != b"0") for ln in lines[1 + R : 1 + R + C]]

    sol = solve_nonogram(R, C, rc, cc)
    out = bytearray()
    for r in range(R):
        row = sol[r]
        for c in range(C):
            out.append(35 if (row >> c) & 1 else 46)
        out.append(10)

    out_p = out_d + b"/" + fn[:-3] + b".out"
    try:
        fd = posix.open(out_p, 577, 420)
    except FileNotFoundError:
        posix.mkdir(out_d)
        fd = posix.open(out_p, 577, 420)
    posix.write(fd, out)
    posix.close(fd)


main()
