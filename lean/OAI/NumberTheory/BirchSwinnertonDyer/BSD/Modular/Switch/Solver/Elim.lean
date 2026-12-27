module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Certificate

/-!
# Tactic internals: elimination
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Lean Meta

namespace BSD.Modular.Switch.Solver

/-!
Elimination works with two kinds of rows, polynomial equations u = 0
and polynomial inequations v ≠ 0.

* Basic simplification at all times: normalize, remove nonvanishing factors.
  Some factoring on the inequation side. For a special transcendental variable
  we can replace certain equations with systems by collecting coefficients.
* Take an equation z with top variable i of degree d. Any other row r of degree
  ≥ d in i may be replaced by its pseudo-remainder (branch on leading coefficient's
  vanishing as needed).
* If stuck, project out highest variable. (See also `saturate`.)

Not designed as a decision procedure; small problems, heuristic orderings.
-/

initialize registerTraceClass `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash

structure DB where
  rows : List Row := []
  -- includes all active rows
  past : List Row := []
  deriving Inhabited

namespace DB

def erase (db : DB) (r : Row) : DB :=
  { db with rows := db.rows.filter (·.p != r.p) }

def lookup (db : DB) (g : G) (p : P) : Option Row :=
  if p.key == 0 then some ⟨.num g p.lead.2,p⟩
  else
    let c := p.content
    let q := p.divNum c
    (db.past.find? (·.p == q)).map fun r =>
      if c == 1 then r
      else ⟨r.times g (.num g c),p⟩

partial def extract (p q : P) (d : Nat := 0) : MetaM (P × Nat) := do
  if p.key == 0 then return (p,d)
  let some s := p.exact? q | return (p,d)
  s.check
  extract s q (d+1)

/-- Divide out all factors in a supplied list of known nonvanishings. -/
def strip (g : G) (r : Row) (ns : List Row) : MetaM (Option Row) := do
  let mut p := r.p
  let mut removed := []
  for n in ns do
    if p.key == 0 then break
    let (s,d) ← extract p n.p
    if d > 0 then
      p := s
      removed := (if d == 1 then n.toCert else n.npow g d) :: removed
  if removed.isEmpty then return none
  let den := P.combine (Cert.times · g ·) default removed
  return some ⟨r.divide g den p.code,p⟩

def clash? (g : G) (r s : Row) : Option Expr := do
  guard (r.nz != s.nz)
  let (n,z) := if r.nz then (r,s) else (s,r)
  if r.p == s.p then return n.absurd g z.toCert
  let q ← n.p.exact? z.p
  return n.absurd g (z.zmul g q.code)

/-- Take a variable out of a nonvanishing. -/
def peel? (g : G) (r : Row) : Option (List Row) := do
  guard r.nz
  let m := r.p.commonMon
  guard (m != 0)
  let i := P.vTop m
  let x := P.x i
  guard (r.p != x)
  let q ← r.p.exact? x
  let pair := r.nsplit g (cx i) q.code
  return [⟨pair.1,x⟩,⟨pair.2,q⟩]

/-- Accept new rows, simplifying, keeping active rows primitive and nonconstant. -/
partial def ingest (g : G) (db : DB) (rs : List Row) : MetaM (Expr ⊕ DB) := do
  let t :: rest := rs | return .inr db
  t.p.check
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "ingest {t.repr}"
  if t.p.key == 0 then
    let n := Cert.num g t.p.lead.2
    if t.nz != n.nz then return .inl (t.absurd g n)
    return ← ingest g db rest
  let r := t.prim g
  let old? := db.past.find? (·.p == r.p)
  if let some old := old? then
    if old.nz != r.nz then return .inl (r.absurd g old.toCert)
    if db.rows.any (·.p == r.p) then return ← ingest g db rest
  let db := if old?.isSome then db else { db with past := r :: db.past }
  if let some pf := db.rows.findSome? (clash? g r) then return .inl pf
  let ns := db.rows.filter (·.nz)
  if let some s ← strip g r ns then return ← ingest g db (s::rest)
  if let some pieces := peel? g r then return ← ingest g db (pieces ++ rest)
  if r.nz then
    let mut keep := []
    let mut replaced := rest
    for s in db.rows do
      if let some t ← strip g s [r] then replaced := t :: replaced
      else keep := s :: keep
    ingest g { db with rows := r :: keep.reverse } replaced
  else
    ingest g { db with rows := r :: db.rows } rest

/-- Choose reduction. Same-top usually before inner reductions, univariate
before multi, small polynomials and constant leading coefficients preferred. -/
def pair? (db : DB) (g : G) : Option (Row × Row) := Id.run do
  let mut best := 0
  let mut pair := none
  let eqs := db.rows.filter (!·.nz)
  for z in eqs do
    let i := z.p.top
    let d := z.p.deg
    let minimal := !(eqs.any fun t => t.p.top == i && t.p.deg < d)
    let b := z.p.lc
    let uni := z.p.cap == P.factor i d
    let cost := 3*z.p.size.log2 +
      (if uni then 0 else 4) + (if minimal then 0 else 5) +
      (if b.key == 0 then 0 else if (db.lookup g b).isSome then 4 else 9)
    for r in db.rows do
      if r.p == z.p then continue
      let e := r.p.degAt i
      if e < d then continue
      let inner := r.p.top > i
      let score := cost + r.p.size.log2 + (if r.nz then 2 else 0)
        + (if inner then (if uni then 1 else 14) else 0)
        + (if uni then 1 else (e-d+1).log2 * 2)
      if pair.isNone || score < best then
        pair := some (z,r)
        best := score
  return pair

abbrev More := DB → List Row → MetaM Expr

/-- Arrange for leading coefficient nonzero. -/
def pivot (db : DB) (g : G) (r : Row) (more : More) (k : Row → MetaM Expr) : MetaM Expr := do
  let low z := more (db.erase r) [z,r.lower g z.toCert]
  let p := r.p.lc
  if let some u := db.lookup g p then
    if u.nz then k u else low u
  else
    trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "split {p.toBriefString}"
    branch g p low k

def reduce (db : DB) (g : G) (z r : Row) (more : More) : MetaM Expr := do
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "reduce {r.repr} by {z.repr}"
  if (db.lookup g z.p.lc).isNone then
    if let some r' ← r.reduce? g z none then return ← more (db.erase r) [r']
  db.pivot g z more fun n => do
    let some r' ← r.reduce? g z (some n.toCert)
      | throwError "splash: internal reduction failure"
    more (db.erase r) [n,r']

/-- If an exact common factor found, use it before projecting. -/
def shared? (g : G) (z n : Row) : Option Row := do
  let (d,q,u) ← z.p.common? n.p
  guard (d.key != 0)
  let c := (n.nsplit g d.code u.code).1
  return ⟨z.divide g c q.code,q⟩

/-- Last resort: project. -/
def project (db : DB) (g : G) (more : More) : MetaM Expr := do
  let i := db.rows.foldl (fun a r => max a r.p.top) 0
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "project v{i}"
  let (rs,below) := db.rows.partition (·.p.top == i)
  if let some z := rs.find? (!·.nz) then
    let ns := rs.filter (·.nz)
    if let some q := ns.findSome? (shared? g z) then
      return ← more (db.erase z) [q]
    db.pivot g z more fun h => do
      let n ← saturate g z h.toCert ns
      more { db with rows := below } [h,n]
  else
    let some r := rs.head? | throwError "splash: no contradiction"
    -- Only nonvanishings in this variable; replace one by its leading coefficient
    db.pivot g r more fun h => more (db.erase r) [h]

partial def solve (g : G) (db : DB) (rs : List Row) : MetaM Expr := do
  withIncRecDepth do
    match ← ingest g db rs with
    | .inl e =>
      trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "done"
      return e
    | .inr db =>
      if let some m := g.mark? then
        if let some r := db.rows.find? (fun r => !r.nz && r.p.top == m.idx) then
          trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "cut {r.repr}"
          return ← solve g (db.erase r) (r.cut g m)
      if let some (z,r) := db.pair? g then db.reduce g z r (solve g)
      else db.project g (solve g)

end DB

/-! ### Reifying rational expressions -/

structure Fr where
  p : P
  d : P
  a : Expr -- numerator circuit
  b : Expr
  pf : Expr
  deriving Inhabited

structure Fraction extends Fr where
  x : Expr
  deriving Inhabited

def Fr.nat (g : G) (n : Nat) (cast : Bool) : Fr :=
  let pf :=
    if !cast && n == 0 then g.app ``Scene.qZero #[]
    else if !cast && n == 1 then g.app ``Scene.qOne #[]
    else g.app ``Scene.qNat #[lit n]
  ⟨P.num n,1,cn n,cn 1,pf⟩

def Fr.x (g : G) (i : Nat) : Fr :=
  ⟨P.x i,1,cx i,cn 1,g.app ``Scene.qX #[lit i]⟩

namespace Fraction

def neg (f : Fraction) (g : G) : Fr :=
  ⟨-f.p,f.d,cneg f.a,f.b,g.app ``Scene.qNeg #[f.x,f.a,f.b,f.pf]⟩

def pow (f : Fraction) (g : G) (n : Nat) : MetaM Fr := do
  let (b',eq) :=
    if f.b == cn 1 then (cn 1,g.app ``Scene.onePow #[lit n])
    else
      let t := cpow f.b n
      (t,g.same t t)
  return ⟨← f.p.powSafe n, ← f.d.powSafe n, cpow f.a n, b',
    g.app ``Scene.qPow #[f.x,lit n,f.a,f.b,b',f.pf,eq]⟩

def short (a b : Expr) :=
  if a == cn 1 then b else if b == cn 1 then a else cmul a b

def mul (f : Fraction) (g : G) (h : Fraction) : MetaM Fr := do
  let b := short f.b h.b
  return ⟨← f.p.mulSafe h.p, ← f.d.mulSafe h.d, cmul f.a h.a, b,
    g.app ``Scene.qMul #[f.x,h.x,f.a,f.b,h.a,h.b,b,f.pf,h.pf,g.same (cmul f.b h.b) b]⟩

def div (f : Fraction) (g : G) (h : Fraction) (n : Expr) : MetaM Fr := do
  let b := short f.b h.a
  return ⟨← f.p.mulSafe h.d, ← f.d.mulSafe h.p, cmul f.a h.b, b,
    g.app ``Scene.qDiv #[f.x,h.x,f.a,f.b,h.a,h.b,b,f.pf,h.pf,n,g.same (cmul f.b h.a) b]⟩

def inv (f : Fraction) (g : G) (n : Expr) : Fr :=
  ⟨f.d,f.p,f.b,f.a,g.app ``Scene.qInv #[f.x,f.a,f.b,f.pf,n]⟩

def den (f : Fraction) (g : G) : Cert :=
  ⟨true,f.b,g.app ``Scene.qDen #[f.x,f.a,f.b,f.pf]⟩

def scale (f : Fraction) (g : G) (n : Cert) (q : P) (r : Expr) :
    MetaM (P × Expr × Expr) := do
  if f.b == n.code then return (f.p,f.a,f.pf)
  if q == 1 then return (f.p,f.a,g.app ``Scene.qChangeD
    #[f.x,f.a,f.b,n.code,f.pf,g.same f.b n.code])
  q.check
  return (← f.p.mulSafe q, cmul f.a r, g.app ``Scene.qShift
    #[f.x,f.a,f.b,r,n.code,f.pf,g.same (cmul f.b r) n.code,n.pf])

def add (f : Fraction) (g : G) (h : Fraction) (sub : Bool) : MetaM Fr := do
  let fn := f.den g
  let hn := h.den g
  if f.d == 1 then return ← finish h.d hn h.d h.b 1 (cn 1)
  if h.d == 1 then return ← finish f.d fn 1 (cn 1) f.d f.b
  if let some q := f.d.exact? h.d then return ← finish f.d fn 1 (cn 1) q q.code
  if let some q := h.d.exact? f.d then return ← finish h.d hn q q.code 1 (cn 1)
  if let some (k,x,y) := f.d.common? h.d then
    y.check
    let yn := (hn.nsplit g k.code y.code).2
    return ← finish (← f.d.mulSafe y) (fn.times g yn) y yn.code x x.code
  finish (← f.d.mulSafe h.d) (fn.times g hn) h.d h.b f.d f.b
where
  finish (d : P) (n : Cert) (u : P) (s : Expr) (v : P) (t : Expr) :
      MetaM Fr := do
    let (p,a,fp) ← f.scale g n u s
    let (q,b,hp) ← h.scale g n v t
    let pf := g.app (if sub then ``Scene.qSub else ``Scene.qAdd)
      #[f.x,h.x,a,b,n.code,fp,hp]
    let r := if sub then p - q else p + q
    r.check
    return ⟨r,d,cadd a (if sub then cneg b else b),n.code,pf⟩

/-- Optional cancellation at an intermediate expression. -/
def cancel (f : Fraction) (g : G) : MetaM Fraction := do
  if f.d.key == 0 then return f
  if let some q := f.p.exact? f.d then return ← go q 1 f.b
  if let some (r,p,d) := f.p.common? f.d then
    if r.key != 0 then return ← go p d r.code
  return f
where
  go (p d : P) (r : Expr) : MetaM Fraction := do
    p.check
    d.check
    let a := p.code
    let b := d.code
    let pf := g.app ``Scene.qCancel #[f.x,f.a,f.b,a,b,r,f.pf,
      g.same f.a (cmul a r),g.same f.b (cmul b r)]
    return ⟨⟨p,d,a,b,pf⟩,f.x⟩

end Fraction

end BSD.Modular.Switch.Solver

end OAI.NumberTheory.BirchSwinnertonDyer
