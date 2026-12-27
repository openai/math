module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Poly

/-!
# Tactic internals: generating certificates
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Lean Meta

namespace BSD.Modular.Switch.Solver

structure Mark where
  k : Expr
  idx : Nat
  proof : Expr
  deriving Inhabited

structure G where
  u : Level
  s : Expr
  mark? : Option Mark := none
  deriving Inhabited

def G.app (g : G) (name : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst name [g.u]) g.s) args

abbrev lit := mkRawNatLit

def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def cn (n : Nat) := mkApp (mkConst ``C.nat) (lit n)
def cx (i : Nat) := mkApp (mkConst ``C.x) (lit i)
def cneg := mkApp (mkConst ``C.neg)
def cadd := mkApp2 (mkConst ``C.add)
def cmul := mkApp2 (mkConst ``C.mul)
def cpow (e : Expr) (n : Nat) := mkApp2 (mkConst ``C.pow) e (lit n)

def ci (n : Int) := if n < 0 then cneg (cn n.natAbs) else cn n.natAbs

/-- Produce circuit over variables through p.top only. -/
partial def P.code (p : P) : Expr :=
  if p.key == 0 then ci p.lead.2
  else
    let x := cx p.top
    P.combine cadd (cn 0) (p.coeffs.map fun (d,a) =>
      let y := a.code
      if d == 0 then y
      else
        let w := if d == 1 then x else cpow x d
        if y == cn 1 then w
        else if y == ci (-1) then cneg w
        else cmul y w)

def G.same (g : G) (a b : Expr) : Expr :=
  if a == b then g.app ``Scene.reflex #[a]
  else if a == cmul (cn 1) b then g.app ``Scene.oneMul #[b]
  else if a == cmul b (cn 1) then g.app ``Scene.mulOne #[b]
  else g.app ``Scene.same #[a,b,yes]

structure Cert where
  nz : Bool
  code : Expr
  pf : Expr
  deriving Inhabited

namespace Cert

def prop (g : G) (nz : Bool) (e : Expr) : Expr :=
  g.app (if nz then ``Scene.N else ``Scene.Z) #[e]

def cast (a : Cert) (g : G) (e : Expr) : Cert :=
  if a.code == e then a else
    let th := if a.nz then ``Scene.nChange else ``Scene.zChange
    ⟨a.nz,e,g.app th #[a.code,e,g.same a.code e,a.pf]⟩

def absurd (a : Cert) (g : G) (b : Cert) : Expr :=
  let (z,n) := if a.nz then (b,a) else (a,b)
  g.app ``Scene.absurd #[z.code,z.pf,(n.cast g z.code).pf]

def num (g : G) (c : Int) : Cert :=
  if c == 0 then ⟨false,cn 0,g.app ``Scene.zZero #[]⟩
  else
    let p := g.app ``Scene.nPos #[lit (c.natAbs - 1)]
    let r := if c < 0 then g.app ``Scene.nNeg #[cn c.natAbs,p] else p
    ⟨true,ci c,r⟩

def zmul (a : Cert) (g : G) (e : Expr) : Cert :=
  ⟨false,cmul a.code e,g.app ``Scene.zMul #[a.code,e,a.pf]⟩

def times (a : Cert) (g : G) (n : Cert) : Cert :=
  if a.nz then
    ⟨true,cmul a.code n.code,g.app ``Scene.nMul #[a.code,n.code,a.pf,n.pf]⟩
  else a.zmul g n.code

def plus (a : Cert) (g : G) (z : Cert) : Cert :=
  let th := if a.nz then ``Scene.nAdd else ``Scene.zAdd
  ⟨a.nz,cadd a.code z.code,g.app th #[a.code,z.code,a.pf,z.pf]⟩

def npow (a : Cert) (g : G) (n : Nat) : Cert :=
  ⟨true,cpow a.code n,g.app ``Scene.nPow #[a.code,lit n,a.pf]⟩

def nsplit (a : Cert) (g : G) (e f : Expr) : Cert × Cert :=
  let pf := (a.cast g (cmul e f)).pf
  (⟨true,e,g.app ``Scene.nLeft #[e,f,pf]⟩,
   ⟨true,f,g.app ``Scene.nRight #[e,f,pf]⟩)

def divide (a : Cert) (g : G) (n : Cert) (quot : Expr) : Cert :=
  if n.code == cn 1 then a.cast g quot
  else if a.nz then (a.nsplit g quot n.code).1
  else
    let pf := (a.cast g (cmul quot n.code)).pf
    ⟨false,quot,g.app ``Scene.zCancel #[quot,n.code,pf,n.pf]⟩

end Cert

structure Row extends Cert where
  p : P
  deriving Inhabited

def Row.repr (r : Row) : String :=
  (if r.nz then "NZ " else "=0 ") ++ r.p.toBriefString

/-- Normalize content; optionally also convert to an expanded circuit. -/
def Row.prim (r : Row) (g : G) (expand : Bool := false) : Row :=
  let c := r.p.content
  if c == 0 then r
  else if !expand && c == 1 then r
  else if !expand && c == -1 then ⟨r.times g (.num g (-1)), -r.p⟩
  else
    let q := r.p.divNum c
    ⟨r.divide g (.num g c) q.code,q⟩

/-- By cases. Try the nonvanishing branch first; try to discard unused branches. -/
def branch (g : G) (p : P) (no yes : Row → MetaM Expr) : MetaM Expr := do
  let e := p.code
  let run (nz : Bool) := withLocalDeclD `fact (Cert.prop g nz e) fun h => do
    let k ← (if nz then yes else no) ⟨⟨nz,e,h⟩,p⟩
    if k.containsFVar h.fvarId! then return (true,← mkLambdaFVars #[h] k)
    else return (false,k)
  let (used,a) ← run true
  unless used do return a
  let (used,b) ← run false
  unless used do return b
  return g.app ``Scene.split #[e,b,a]

def markCert (g : G) (m : Mark) : Cert :=
  ⟨true,cx m.idx,g.app ``Scene.markNonzero #[m.k,lit m.idx,m.proof]⟩

structure Band where
  i : Expr
  j : Expr
  code : Expr
  pf : Expr
  cut : Cert → List Row
  deriving Inhabited

def Band.leaf (g : G) (m : Mark) (d : Nat) (p : P) : Band :=
  let e := p.code
  let t := (markCert g m).npow g d
  let i := lit d
  ⟨i,i,cmul e t.code,g.app ``Scene.bandOne #[m.k,lit m.idx,i,e,m.proof,yes],
   fun z => [⟨z.divide g t e,p⟩]⟩

def Band.combine (g : G) (m : Mark) (a b : Band) : Band :=
  let args := #[m.k,lit m.idx,a.i,a.j,b.i,b.j,a.code,b.code]
  let pf := g.app ``Scene.bandAdd (args ++ #[a.pf,b.pf,yes])
  ⟨a.i,b.j,cadd a.code b.code,pf, fun z =>
    let both := g.app ``Scene.bandCut (args ++ #[m.proof,a.pf,b.pf,yes,z.pf])
    a.cut ⟨false,a.code,.proj ``And 0 both⟩ ++
    b.cut ⟨false,b.code,.proj ``And 1 both⟩⟩

def Row.cut (r : Row) (g : G) (m : Mark) : List Row :=
  let band := P.combine (Band.combine g m) default
    (r.p.coeffs.map fun (d,p) => Band.leaf g m d p)
  band.cut (r.cast g band.code)

/-- Pseudoreduce `r` in the main variable of an equation `z`. Pass a certificate
of nonvanishing of the leading coefficient if available. If none, stops at first
step requiring a nonconstant denominator. Returns none iff no progress.
-/
partial def Row.reduce? (r : Row) (g : G) (z : Row) (hn : Option Cert) :
    MetaM (Option Row) := do
  let i := z.p.top
  let d := z.p.deg
  let b := z.p.lc
  let c := b.content
  let u := b.divNum c
  go i d b c u r.p [] 0
where
  go (i d : Nat) (b : P) (c : Int) (u : P)
      (p : P) (ms : List Cert) (q : P) : MetaM (Option Row) := do
    let e := p.degAt i
    if e < d then return finish p ms q
    let a := p.coeff i e
    let some (n,num,den) := step? a b c u | return finish p ms q
    let t := num.shiftMul (P.factor i (e-d)) (-1)
    let p' := (← p.mulSafe den) + (← z.p.mulSafe t)
    p'.check
    if p'.degAt i ≥ e then throwError "splash: internal reduction error"
    let q' := (← q.mulSafe den) + t
    q'.check
    go i d b c u p' (if den == 1 then ms else n::ms) q'
  step? (a b : P) (c : Int) (u : P) : Option (Cert × P × P) := do
    if let some v := a.exact? u then
      let d : Int := Nat.gcd c.natAbs v.content.natAbs
      let s := c/d
      return (.num g s, v.divNum d, P.num s)
    let h ← hn
    if let some (gcd,num,den) := a.common? b then
      let n := (h.nsplit g gcd.code den.code).2
      return (n,num,den)
    return (h,a,b)
  finish (p : P) (ms : List Cert) (q : P) : Option Row :=
    if p == r.p then none
    else
      let t := if ms.isEmpty then r.toCert
        else r.times g (P.combine (Cert.times · g ·) default ms)
      let t := t.plus g (z.zmul g q.code)
      some (Row.prim ⟨t,p⟩ g true)

/-- Drop top coefficient when it vanishes. -/
def Row.lower (r : Row) (g : G) (z : Cert) : Row :=
  let t := P.factor r.p.top r.p.deg
  let p := r.p + r.p.lc.shiftMul t (-1)
  let c := r.plus g (z.zmul g (P.mon t (-1)).code)
  Row.prim ⟨c,p⟩ g true

/--
Given pivot `z` of degree d, leading coefficient nonzero, and a list of
nonvanishings `ns`, return a single nonvanishing of lower degree. Namely,
reduce the product^d mod pivot. Motivation: after specializing coefficients
in a field, nonzero remainder implies there is a root (in an algebraic closure)
of the pivot avoiding all the nonvanishment constraints' zero loci, by considering
multiplicities in the pivot.
-/
partial def saturate (g : G) (z : Row) (lc : Cert) (ns : List Row) : MetaM Row := do
  let base :: rest := ns | return ⟨.num g 1, 1⟩
  let b ← rest.foldlM mul (← reduce base)
  power b z.p.deg
where
  reduce (r : Row) : MetaM Row := do
    if let some q ← r.reduce? g z (some lc) then return q
    return r
  mul (a b : Row) : MetaM Row := do
    if a.p == 0 then return a
    reduce ⟨a.times g b.toCert, ← a.p.mulSafe b.p⟩
  power (a : Row) (n : Nat) : MetaM Row := do
    if n ≤ 1 then return a
    let t ← power a (n/2)
    let u ← mul t t
    if n%2 == 0 then return u
    mul a u

end BSD.Modular.Switch.Solver

end OAI.NumberTheory.BirchSwinnertonDyer
