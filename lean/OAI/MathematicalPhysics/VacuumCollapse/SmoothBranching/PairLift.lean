module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Arithmetic with a pair-product lift

`pairlift` is for proving inequalities in linear ordered fields. In
power it's like `nlinarith only` but with some disjunctions, e.g. to
handle min, max, abs. It's intended to be reasonably fast for the
small-scale use case of a few scalars and inequalities.

As with `karith`, use a short, explicit list of hints (comparison
proofs). There's no access to the whole context. See the docstring
of the tactic for supported syntax and tips.

## Design

* Parse to polynomial constraints, including some splits: two
  alternative lists of constraints.
* Incremental dual simplex with integer-scaled rows, lazy insertion
  of product inequalities (reformulation-linearization).
* Branch recursively for splits, with some pruning of irrelevant
  splits after a subtree returns.
* Proof production: like `karith`, proof-carrying Horner polynomials.
  The LP runs on a separate representation (sparse, Kronecker keys).
  Use its certificate to construct proof terms for a positive
  combination of constraints. Proof size/cost largely independent
  of the steps in the LP for a given certificate. Thanks to the
  author of `KArith` for that tactic: parts of this file (especially
  polynomial normalization) are directly adapted from there; we
  reuse its lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PairLift

set_option autoImplicit false

/-! ## Sparse dual simplex

Search uses the reformulation-linearization method (monomials as
independent variables), testing LP models and adding violated cuts.

The LP is homogeneous strict; each inequality comes from a proof about
a polynomial over the field. Coefficients and certificates made
integral by scaling. We use a fresh LP variable even for the monomial
1 and introduce `1 > 0`; thus the model search can use `≥ 1` for strict.
-/

meta section

open Lean

abbrev Coeffs := List (Nat × Int)

/-- Both LP rows and cuts have integer scaling. -/
structure Row where
  /-- Coefficient of 1, for RHS constant (not monomial variable). -/
  c : Int
  /-- Positive denominator. -/
  d : Nat
  /-- Nonbasic coefficients, sorted by key (used as Bland's ordering).
  The basic variable isn't included. -/
  v : Coeffs
  deriving Inhabited

namespace Row

/-- Read a coefficient, or 0. -/
def coeff (i : Nat) : Coeffs → Int
  | [] => 0
  | (j, x) :: v => if i == j then x else if i > j then coeff i v else 0

def norm (s : Row) : Row :=
  if s.d == 1 then s
  else
    let g := (s.v.foldl (fun d p => d.gcd p.2.natAbs) (s.d.gcd s.c.natAbs))
    if g == 1 then s else ⟨s.c.tdiv g, s.d / g, s.v.map fun (i, a) => (i, a.tdiv g)⟩

def remove (i : Nat) (v : Coeffs) : Coeffs := go [] v
where go (acc : Coeffs) : Coeffs → Coeffs
        | [] => acc.reverse
        | p :: t => if p.1 == i then acc.reverseAux t else go (p :: acc) t

/-- Merge linear combination of sorted vectors. Nonzero scales. -/
partial def merge (a b : Int) (u v acc : Coeffs) : Coeffs :=
  match u, v with
  | [], _ => acc.reverseAux (if b == 1 then v else v.map fun (i, y) => (i, b * y))
  | _, [] => acc.reverseAux (if a == 1 then u else u.map fun (i, x) => (i, a * x))
  | (i, x) :: ut, (j, y) :: vt =>
      if i == j then
        let z := a * x + b * y
        merge a b ut vt (if z == 0 then acc else (i, z) :: acc)
      else if i < j then
        merge a b ut v ((i, a * x) :: acc)
      else
        merge a b u vt ((j, b * y) :: acc)

/-- Solve row at key i for entering key j, coefficient x. -/
def solve (i j : Nat) (x : Int) (s : Row) : Row :=
  let k := if x < 0 then 1 else -1
  ⟨k * s.c, x.natAbs, merge k (-k) (remove j s.v) [(i, s.d)] []⟩

/-- Substitute j with f/d, encoded as d>0, c, (f - d·j) coefficients. -/
def elim (s : Row) (x : Int) (t : Row) : Row :=
  norm ⟨s.c * t.d + x * t.c, s.d * t.d, merge t.d x s.v t.v []⟩

def minusSelf (s : Row) (j : Nat) : Row :=
  { s with v := merge 1 1 s.v [(j, -(s.d : Int))] [] }

end Row

abbrev Mono := Nat

/-- Proof reconstruction instructions. -/
inductive Tag where
  /-- Use a nonnegative fact by its global id -/
  | one (i : Nat)
  /-- Product of two nonnegative facts -/
  | cross (i j : Nat)
  /-- Equality times signed monomial -/
  | move (i : Nat) (m : Mono) (neg : Bool)
  deriving Inhabited

/-- A lemma usable as LP constraint. -/
structure Cut where
  tag : Tag
  strict : Bool
  /-- Multiplier at proof reconstruction (denominator for v). -/
  d : Nat
  /-- Key encodes monomial. Even. -/
  v : Coeffs
  deriving Inhabited

abbrev Cert := Array (Tag × Nat)

private def money (x : Nat) : CoreM Unit := do
  if x.log2 > 8192 then throwError "pairlift: numbers too large"

/-- Tableau. Keys even = original free variable; odd = nonnegative slack.
Each basic expressed by its row in nonbasics. -/
structure LP where
  bank : Array Cut := #[]
  basic : Array (Nat × Row) := #[]

namespace LP

/-- Insert violated cut. -/
def add (t : LP) (c : Cut) : LP := Id.run do
  let mut r : Row := ⟨if c.strict then -1 else 0, 1, c.v⟩
  for (k, s) in t.basic do
    if k % 2 == 0 && Row.coeff k c.v != 0 then
      r := r.elim (Row.coeff k r.v) (s.minusSelf k)
  return ⟨t.bank.push c, t.basic.push (2 * t.bank.size + 1, r)⟩

def bad (t : LP) : Option (Nat × Row) :=
  t.basic.foldl (fun best p =>
    if p.2.c < 0 && p.1 % 2 == 1 && (best.all fun q => p.1 < q.1) then some p else best) none

/-- Inconsistent if a negative slack with no entering option.
Indeed the resulting dictionary row reads
`den * slack(i) - ∑ a_j * slack(j) = -positive` with all a_j<0.
The corresponding nonnegative multipliers give a vanishing
combination of the homogeneous inequalities with some strict. -/
def cert (t : LP) (i : Nat) (r : Row) : Cert :=
  ((i, (r.d : Int)) :: r.v).foldl (fun a (k, x) =>
    let b := t.bank[k / 2]!
    a.push (b.tag, x.natAbs * b.d)) #[]

private def check (r : Row) : CoreM Row := do
  money r.d
  money r.c.natAbs
  for (_, x) in r.v do money x.natAbs
  return r

def pivot (t : LP) (i : Nat) (s : Row) (j : Nat) (x : Int) : CoreM LP := do
  let u := s.solve i j x
  let d := u.minusSelf j
  let mut basic := Array.mkEmpty t.basic.size
  for p in t.basic do
    if i == p.1 then
      basic := basic.push (j, u)
    else
      let y := Row.coeff j p.2.v
      if y == 0 then basic := basic.push p
      else basic := basic.push (p.1, ← check (p.2.elim y d))
  return { t with basic }

partial def repair (t : LP) : CoreM (Cert ⊕ LP) := do
  let some (i, r) := t.bad | return .inr t
  let enter := (r.v.find? fun p => p.1 % 2 == 0) <|> (r.v.find? fun p => p.2 > 0)
  let some (j, x) := enter | return .inl (t.cert i r)
  checkSystem "pairlift"
  repair (← t.pivot i r j x)

/-- Integer-scaled LP model -/
abbrev Model := Std.HashMap Nat Int

def model (t : LP) : Model := Id.run do
  let mut d := 1
  for (i, r) in t.basic do
    if r.c != 0 && i % 2 == 0 then
      d := d.lcm r.d
  let mut m := ∅
  for (i, r) in t.basic do
    if r.c != 0 && i % 2 == 0 then
      m := m.insert i (if r.d == d then r.c else r.c * (d / r.d : Nat))
  return m

end LP

def Cut.viol (c : Cut) (m : LP.Model) : Bool :=
  let x := c.v.foldl (fun s (i, a) =>
    if let some y := m[i]? then s + a * y else s) 0
  x < 0 || (x == 0 && c.strict)

namespace LP

partial def run (t : LP) (cuts : Array Cut) : CoreM (Cert ⊕ (LP × Model)) := do
  let m := t.model
  let some c := cuts.find? (·.viol m) | return .inr (t, m)
  if t.bank.size ≥ 2048 then throwError "pairlift: LP too large"
  checkSystem "pairlift"
  let u := t.add c
  discard <| check u.basic.back!.2
  match ← u.repair with
  | .inl w => return .inl w
  | .inr v => run v cuts

end LP
end

/-! ## Polynomial normalization -/

meta section

-- Adapted from KArith (normalization backend)

open Lean Meta KArith

class Ctx where
  ground : Expr
  ordered : Expr

variable [Ctx]

def kconst (n : Name) := mkApp (mkConst n) Ctx.ground
def app (n : Name) (args : Array Expr) : Expr := mkAppN (kconst n) args

def truth : Expr := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

structure Coeff where
  q : Rat
  exp : Expr
  deriving Inhabited

inductive Poly where
  | c (k : Coeff)
  | h (i : Nat) (x : Expr) (p q : Poly) (exp : Expr)
  deriving Inhabited

structure Result where
  nf : Poly
  pf : Expr
  deriving Inhabited

def makeCoeff (q : Rat) : Coeff :=
  let code := mkApp3 (mkConst ``Code.mk) (mkRawNatLit q.num.toNat)
    (mkRawNatLit (-q.num).toNat) (mkRawNatLit (q.den - 1))
  ⟨q, mkApp (kconst ``Code.val) code⟩

def mkCoeff (q : Rat) : CoreM Coeff := do
  if q.num.natAbs.log2 > 4096 || q.den.log2 > 4096 then
    throwError "coefficient too large"
  return makeCoeff q

def Coeff.code (k : Coeff) := k.exp.appArg!

def zeroP := Poly.c (makeCoeff 0)
def oneP := Poly.c (makeCoeff 1)

def Poly.e : Poly → Expr
  | .c k => k.exp
  | .h _ _ _ _ v => v

def mkH (i : Nat) (x : Expr) (p q : Poly) :=
  Poly.h i x p q (mkApp3 (kconst ``H) x p.e q.e)

def Poly.isZero : Poly → Bool
  | .c k => k.q == 0
  | _ => false
def Poly.isOne : Poly → Bool
  | .c k => k.q == 1
  | _ => false

partial def negP (a : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "KArith"
  match a with
  | .c k =>
    if k.q == 0 then return ⟨zeroP, kconst ``neg_z⟩
    return ⟨.c (makeCoeff (-k.q)), app ``Code.neg k.code.getAppArgs⟩
  | .h i x p q _ =>
    let ⟨u, e⟩ ← negP p
    let ⟨v, f⟩ ← negP q
    return ⟨mkH i x u v, app ``neg_h #[x, p.e, q.e, u.e, v.e, e, f]⟩

partial def addP (a b : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "KArith"
  if a.isZero then return ⟨b, app ``add_lz #[b.e]⟩
  if b.isZero then return ⟨a, app ``add_rz #[a.e]⟩
  match a, b with
  | .c k, .c l =>
    let m ← mkCoeff (k.q + l.q)
    return ⟨.c m, app ``Code.add #[k.code, l.code, m.code, truth]⟩
  | .h i x p q _, .c _ => left i x p q
  | .c _, .h j y r s _ => right j y r s
  | .h i x p q _, .h j y r s _ =>
    match compare i j with
    | .lt => left i x p q
    | .gt => right j y r s
    | .eq =>
      let ⟨u, e⟩ ← addP p r
      let ⟨v, f⟩ ← addP q s
      if u.isZero then
        return ⟨v, app ``add_equal_cancel #[x, p.e, q.e, r.e, s.e, v.e, e, f]⟩
      return ⟨mkH i x u v, app ``add_equal #[x, p.e, q.e, r.e, s.e, u.e, v.e, e, f]⟩
where
  left (i : Nat) (x : Expr) (p q : Poly) : CoreM Result := do
    let ⟨v, e⟩ ← addP q b
    return ⟨mkH i x p v, app ``add_left #[x, p.e, q.e, b.e, v.e, e]⟩
  right (j : Nat) (y : Expr) (r s : Poly) : CoreM Result := do
    let ⟨v, e⟩ ← addP a s
    return ⟨mkH j y r v, app ``add_right #[a.e, y, r.e, s.e, v.e, e]⟩

partial def mulP (a b : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "KArith"
  if a.isZero then return ⟨zeroP, app ``mul_lz #[b.e]⟩
  if b.isZero then return ⟨zeroP, app ``mul_rz #[a.e]⟩
  if a.isOne then return ⟨b, app ``mul_lo #[b.e]⟩
  if b.isOne then return ⟨a, app ``mul_ro #[a.e]⟩
  match a, b with
  | .c k, .c l =>
    let m ← mkCoeff (k.q * l.q)
    return ⟨.c m, app ``Code.mul #[k.code, l.code, m.code, truth]⟩
  | .h i x p q _, .c _ => left i x p q
  | .c _, .h j y r s _ => right j y r s
  | .h i x p q _, .h j y r s _ =>
    match compare i j with
    | .lt => left i x p q
    | .gt => right j y r s
    | .eq =>
      -- For same-head monomials avoid the general case.
      if q.isZero then return ← left i x p q
      if s.isZero then return ← right j y r s
      let ⟨pb, e⟩ ← mulP p b
      let ⟨qr, f⟩ ← mulP q r
      let ⟨u, g⟩ ← addP pb qr
      let ⟨v, h⟩ ← mulP q s
      -- u is nonzero (compare degrees in x).
      return ⟨mkH i x u v, app ``mul_equal
        #[x, p.e, q.e, r.e, s.e, pb.e, qr.e, u.e, v.e, e, f, g, h]⟩
where
  left (i : Nat) (x : Expr) (p q : Poly) : CoreM Result := do
    let ⟨u, e⟩ ← mulP p b
    let ⟨v, f⟩ ← mulP q b
    return ⟨mkH i x u v, app ``mul_left #[x, p.e, q.e, b.e, u.e, v.e, e, f]⟩
  right (j : Nat) (y : Expr) (r s : Poly) : CoreM Result := do
    let ⟨u, e⟩ ← mulP a r
    let ⟨v, f⟩ ← mulP a s
    return ⟨mkH j y u v, app ``mul_right #[a.e, y, r.e, s.e, u.e, v.e, e, f]⟩

partial def powP (a : Poly) (n : Nat) : CoreM Result := do
  if n == 0 then return ⟨oneP, app ``pow_zero' #[a.e]⟩
  if n == 1 then return ⟨a, app ``pow_one' #[a.e]⟩
  if n == 2 then
    let ⟨q, f⟩ ← mulP a a
    return ⟨q, app ``pow_sq #[a.e, q.e, f]⟩
  let even := n % 2 == 0
  let m := if even then n / 2 else n - 1
  let ⟨p, e⟩ ← powP a m
  let ⟨q, f⟩ ← mulP p (if even then p else a)
  return ⟨q, app (if even then ``pow_twice else ``SmoothBranching.KArith.pow_succ')
    #[a.e, mkRawNatLit m, p.e, q.e, e, f]⟩

end

public section

open KArith
attribute [local instance] Ground.field Ground.char Ordered.order Ordered.compatible
section
variable [Ground]

theorem makeEq (a b p : K) (h : a = b) (e : b - a = p) : p = 0 := by
  rw [← e, h, sub_self]

variable [Ordered]

theorem ofEq (p : K) (h : p = 0) : Good false p := le_of_eq h.symm
theorem moveEq (p q r : K) (h : p = 0) (e : p * q = r) : Good false r :=
  ofEq _ (by rw [← e, h, zero_mul])

end
end

meta section
open Lean Meta KArith

/-! ## Normalized facts -/

structure Fact where
  p : Poly
  /-- `some s`: Good s p. `none`: p = 0. -/
  good : Option Bool
  pf : Expr
  deriving Inhabited

namespace Fact

def strict (f : Fact) := f.good.getD false

variable [Ctx]
end Fact

def ord [Ctx] (n : Name) := mkApp (kconst n) Ctx.ordered
def ordApp [Ctx] (n : Name) (args : Array Expr) := mkAppN (ord n) args

namespace Fact

variable [Ctx]

def cg (f : Fact) : Expr :=
  if f.good.isSome then f.pf else ordApp ``ofEq #[f.p.e, f.pf]

def natural (n : Nat) : CoreM Fact := do
  let k ← mkCoeff n
  return ⟨.c k, true, ordApp ``Good.pos #[k.code, truth]⟩

def args (f g : Fact) (r : Result) : Array Expr :=
  #[toExpr f.strict, toExpr g.strict, f.p.e, g.p.e, r.nf.e, f.cg, g.cg, r.pf]

def add (f g : Fact) : CoreM Fact := do
  let r ← addP f.p g.p
  return ⟨r.nf, f.strict || g.strict, ordApp ``Good.add (args f g r)⟩

def mul (f g : Fact) : CoreM Fact := do
  let r ← mulP f.p g.p
  return ⟨r.nf, f.strict && g.strict, ordApp ``Good.mul (args f g r)⟩

def move (f : Fact) (mult : Poly) : CoreM Fact := do
  let r ← mulP f.p mult
  return ⟨r.nf, false, ordApp ``moveEq #[f.p.e, mult.e, r.nf.e, f.pf, r.pf]⟩

def bad (f : Fact) : CoreM Expr := do
  let .c k := f.p | throwError "pairlift: bad certificate"
  return ordApp ``Good.bad #[toExpr f.strict, k.code, truth, f.cg]

end Fact

/-! ## Cut generation -/

/-- Encode a monomial by its exponents as base-4096 digits at atom-indices,
times two. This permits multiplying codes by adding. -/
def unitKey (i : Nat) : Mono := 2 <<< (12 * i)

def isLinear (k : Mono) : Bool :=
  k == 0 || ((k &&& (k - 1)) == 0 && k.log2 % 12 == 1)

/-- Flatten (implementation guard on term count). -/
partial def Poly.flatten (p : Poly) (key deg : Nat)
    (acc : Array (Nat × Rat)) : CoreM (Array (Nat × Rat)) := withIncRecDepth do
  if acc.size ≥ 256 || deg ≥ 512 then throwError "pairlift: polynomial too large"
  match p with
  | .c k => return if k.q == 0 then acc else acc.push (key, k.q)
  | .h i _ a b _ => b.flatten key deg (← a.flatten (key + unitKey i) (deg + 1) acc)

partial def monoP [Ctx] (atoms : Array Expr) (m : Mono) (negate : Bool) : CoreM Poly :=
  withIncRecDepth do
  if m == 0 then return if negate then .c (makeCoeff (-1)) else oneP
  let lsb := m - (m &&& (m - 1))
  let i := lsb.log2 / 12
  return mkH i atoms[i]! (← monoP atoms (m - unitKey i) negate) zeroP

structure Seed where
  id : Nat
  cut : Cut
  eqn : Bool
  deriving Inhabited

def Fact.seed (f : Fact) (id : Nat) : CoreM Seed := do
  let a ← f.p.flatten 0 0 #[]
  let d := a.foldl (fun n p => n.lcm p.2.den) 1
  money d
  let v := (a.qsort (fun p q => p.1 < q.1)).foldr
    (fun (i, q) l => (i, q.num * (d / q.den : Nat)) :: l) []
  return ⟨id, ⟨.one id, f.strict, d, v⟩, f.good.isNone⟩

partial def Cert.prove [Ctx] (atoms : Array Expr) (facts : Array Fact) (c : Cert) :
    CoreM Expr := do
  -- remove common factor
  let d := c.foldl (fun n p => n.gcd p.2) 0
  (← loop d 0 c.size).bad
where
  loop (d i j : Nat) : CoreM Fact := withIncRecDepth do
    if i + 1 ≥ j then
      let (tag, k) := c[i]!
      let f ← match tag with
        | .one a => pure facts[a]!
        | .cross a b => facts[a]!.mul facts[b]!
        | .move a m neg => do facts[a]!.move (← monoP atoms m neg)
      if k == d then return f else f.mul (← Fact.natural (k / d))
    else
      let k := (i + j) / 2
      (← loop d i k).add (← loop d k j)

namespace Seed

def base (seeds : Array Seed) : Array Cut :=
  seeds.foldl (fun cuts s =>
    let cs := cuts.push s.cut
    if !s.eqn then cs else cs.push
      { s.cut with tag := .move s.id 0 true
                   v := s.cut.v.map fun (k, x) => (k, -x) }) #[]

def support (seeds : Array Seed) : Std.HashSet Mono :=
  seeds.foldl (fun supp s => s.cut.v.foldl (fun q p => q.insert p.1) supp) ∅

/-- Add cross products of all inequality pairs. In the cheap mode keep
only products supported on the current monomials; use the leading
monomial to skip. For equations use signed monomial multipliers. -/
def pairs (seeds : Array Seed) (atoms : Nat) (supp : Std.HashSet Mono) (cheap : Bool) :
    CoreM (Array Cut) := do
  let mut cuts := base seeds
  let mut keys := supp.toArray
  for i in [:atoms] do
    if !supp.contains (unitKey i) then keys := keys.push (unitKey i)
  for i in [:seeds.size] do
    let s := seeds[i]!
    let lead := (s.cut.v.getLast?.map Prod.fst).getD 0
    if lead == 0 then continue
    checkSystem "pairlift"
    if cuts.size > 8000 then break
    if s.eqn then
      for m in keys do
        if m == 0 || (cheap && !supp.contains (lead + m)) then continue
        if cheap && !(s.cut.v.all fun p => supp.contains (p.1 + m)) then continue
        for neg in [false, true] do
          cuts := cuts.push {
            s.cut with tag := .move s.id m neg
                       v := s.cut.v.map fun (k, x) => (k + m, if neg then -x else x)
          }
      continue
    for j in [:i + 1] do
      let t := seeds[j]!
      if t.eqn then continue
      let lead' := (t.cut.v.getLast?.map Prod.fst).getD 0
      if lead' == 0 || (cheap && !supp.contains (lead + lead')) then continue
      if s.cut.v.length * t.cut.v.length > 1024 then continue
      let v := s.cut.v.foldl (fun u (m, x) =>
        Row.merge 1 x u (t.cut.v.map fun (k, y) => (k + m, y)) []) []
      if cheap && !(v.all fun p => supp.contains p.1) then continue
      cuts := cuts.push ⟨.cross s.id t.id, s.cut.strict && t.cut.strict, s.cut.d * t.cut.d, v⟩
  return cuts
end Seed

/-! ## Binary lemmas and search -/

structure Alt where
  type : Expr
  /-- fresh hypothesis, only used in proof terms -/
  hyp : FVarId
  seed : Array Seed
  deriving Inhabited

def Alt.lam (a : Alt) (body : Expr) : Expr :=
  .lam `h a.type (body.abstract #[mkFVar a.hyp]) .default

def Alt.occurs (a : Alt) (body : Expr) : Bool :=
  body.hasAnyFVar (· == a.hyp)

def Alt.viol (a : Alt) (m : LP.Model) : Bool :=
  (Seed.base a.seed).any (·.viol m)

structure Split where
  left : Alt
  right : Alt
  either : Expr
  deriving Inhabited

def Split.join (s : Split) (l r : Expr) : Expr :=
  mkApp6 (mkConst ``Or.elim) s.left.type s.right.type (mkConst ``False)
    s.either (s.left.lam l) (s.right.lam r)

def bothViolated (ss : Array Split) (m : LP.Model) :=
  ss.findIdx? fun s => s.left.viol m && s.right.viol m

/-- Solve, branching on disjunctions as needed. Reuse LP basis.
Prune irrelevant splits upon seeing a contradiction on one side. -/
partial def solve [Ctx] (atoms : Array Expr) (facts : Array Fact)
    (active : Array Seed) (ss : Array Split) (lp : LP) : CoreM Expr := withIncRecDepth do
  checkSystem "pairlift"
  match ← lp.run (Seed.base active) with
  | .inl c => c.prove atoms facts
  | .inr (l, m) =>
    if let some i := bothViolated ss m then return ← branch i l
    let supp := Seed.support active
    if supp.all isLinear then
      if ss.isEmpty then throwError "pairlift: could not close linear branch"
      return ← branch 0 l
    match ← l.run (← Seed.pairs active atoms.size supp true) with
    | .inl c => c.prove atoms facts
    | .inr (v, q) =>
      if !ss.isEmpty then return ← branch ((bothViolated ss q).getD 0) v
      match ← v.run (← Seed.pairs active atoms.size supp false) with
      | .inl c => c.prove atoms facts
      | .inr _ => throwError "pairlift: could not close lifted relaxation"
where
  branch (i : Nat) (t : LP) : CoreM Expr := do
    let s := ss[i]!
    let rest := ss.eraseIdx! i
    let l ← solve atoms facts (active ++ s.left.seed) rest t
    if !s.left.occurs l then return l
    let r ← solve atoms facts (active ++ s.right.seed) rest t
    if !s.right.occurs r then return r
    return s.join l r

end

/-! ## Parsing lemmas -/

@[expose] public section
open KArith
attribute [local instance] Ground.field Ground.char Ordered.order Ordered.compatible

noncomputable section
variable [Ground]
theorem div_split (x y : K) :
    x / y * y = x ∨ (y = 0 ∧ x / y = 0) := by
  by_cases h : y = 0
  · exact .inr ⟨h, h.symm ▸ div_zero x⟩
  · exact .inl (div_mul_cancel₀ _ h)

theorem inv_split (x : K) :
    x⁻¹ * x = 1 ∨ (x = 0 ∧ x⁻¹ = 0) := by
  simpa only [one_div] using div_split 1 x

variable [Ordered]

theorem diseq (x y : K) (h : x ≠ y) : x < y ∨ y < x :=
  lt_or_gt_of_ne h

abbrev larger : K → K → K := max
abbrev smaller : K → K → K := min
abbrev geq : K → K → Prop := (· ≥ ·)
abbrev gta : K → K → Prop := (· > ·)
abbrev absolute : K → K := abs

theorem max_one (x y : K) : x ≤ max x y := le_max_left _ _
theorem max_two (x y : K) : y ≤ max x y := le_max_right _ _
theorem max_either (x y : K) : max x y ≤ x ∨ max x y ≤ y :=
  (le_total y x).imp (max_le le_rfl) (max_le · le_rfl)

theorem min_one (x y : K) : min x y ≤ x := min_le_left _ _
theorem min_two (x y : K) : min x y ≤ y := min_le_right _ _

theorem min_either (x y : K) : x ≤ min x y ∨ y ≤ min x y :=
  (le_total x y).imp (le_min le_rfl) (le_min · le_rfl)

theorem max_upper (s : Bool) (x y z : K) (h : Less s (max x y) z) :
    Less s x z ∧ Less s y z := by
  cases s
  · exact max_le_iff.mp h
  · exact max_lt_iff.mp h

theorem min_lower (s : Bool) (x y z : K) (h : Less s z (min x y)) :
    Less s z x ∧ Less s z y := by
  cases s
  · exact le_min_iff.mp h
  · exact lt_min_iff.mp h

theorem max_lower (s : Bool) (x y z : K) (h : Less s z (max x y)) :
    Less s z x ∨ Less s z y := by
  cases s
  · exact le_max_iff.mp h
  · exact lt_max_iff.mp h

theorem min_upper (s : Bool) (x y z : K) (h : Less s (min x y) z) :
    Less s x z ∨ Less s y z := by
  cases s
  · exact min_le_iff.mp h
  · exact min_lt_iff.mp h

abbrev groundFor (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Ground :=
  .mk R

abbrev orderedFor (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    @Ordered (groundFor R) := mkOrdered R

theorem mulSelf (x p : K) (e : x * x = p) : Good false p := e ▸ mul_self_nonneg _

end
end

meta section
open Lean Meta KArith

structure Val where
  x : Expr
  r : Result
  deriving Inhabited

namespace Val
variable [Ctx]

def zero : Val := ⟨kconst ``Op.zero, zeroP, kconst ``KArith.zero⟩
def one : Val := ⟨kconst ``Op.one, oneP, kconst ``KArith.one⟩

def neg (a : Val) : CoreM Result := do
  let ⟨p, h⟩ ← negP a.r.nf
  return ⟨p, app ``KArith.neg #[a.x, a.r.nf.e, p.e, a.r.pf, h]⟩

def bin (a b : Val) (isMul : Bool) : CoreM Result := do
  let p := a.r.nf
  let q := b.r.nf
  let ⟨s, h⟩ ← if isMul then mulP p q else addP p q
  let n := if isMul then ``KArith.mul else ``KArith.add
  return ⟨s, app n #[a.x, b.x, p.e, q.e, s.e, a.r.pf, b.r.pf, h]⟩

def mul (a b : Val) : CoreM Val := do
  return ⟨app ``Op.mul #[a.x, b.x], ← a.bin b true⟩

def sub (a b : Val) : CoreM Result := do
  let p := a.r.nf
  let q := b.r.nf
  let ⟨t, j⟩ ← negP q
  let ⟨s, h⟩ ← addP p t
  return ⟨s, app ``KArith.sub #[a.x, b.x, p.e, q.e, t.e, s.e, a.r.pf, b.r.pf, j, h]⟩
end Val

/-- Relation, read `a ≤ b` (or `<` or `=`). -/
structure Test where
  a : Val
  b : Val
  strict : Option Bool

def Test.type [Ctx] (t : Test) : Expr :=
  match t.strict with
  | some s => ordApp ``Less #[toExpr s, t.a.x, t.b.x]
  | none => mkApp3 (mkConst ``Eq [.one]) (kconst ``K) t.a.x t.b.x

def Test.fact [Ctx] (t : Test) (pf : Expr) : CoreM Fact := do
  let ⟨p, h⟩ ← t.b.sub t.a
  let g := match t.strict with
    | some s => ordApp ``Good.of #[toExpr s, t.a.x, t.b.x, p.e, pf, h]
    | none => app ``makeEq #[t.a.x, t.b.x, p.e, pf, h]
  return ⟨p, t.strict, g⟩

structure ParseState where
  opCache : Std.HashMap (Expr × Expr) Bool := ∅
  cache : Std.HashMap Expr Result := ∅
  atoms : Array Expr := #[]
  /-- index by (surface) head -/
  groups : Std.HashMap Expr (List Nat) := ∅
  facts : Array Fact := #[]
  cost : Nat := 0
  active : Array Seed := #[]
  splits : Array Split := #[]

abbrev M := StateRefT ParseState MetaM

def register (f : Fact) : M Seed := do
  let id := (← get).facts.size
  let s ← f.seed id
  let cost := (← get).cost + s.cut.v.length + 1
  if cost > 512 then throwError "pairlift: representation too large"
  modify fun w => { w with facts := w.facts.push f, cost }
  return s

def pushFact (f : Fact) : M Unit := do
  let s ← register f
  modify fun w => { w with active := w.active.push s }

variable [Ctx]

def push (t : Test) (pf : Expr) : M Unit := do
  pushFact (← t.fact pf)

def testAlt (t : Test) (extra : Option Test) : M Alt := do
  let id ← mkFreshFVarId
  let h := mkFVar id
  match extra with
  | none => return ⟨t.type, id, #[← register (← t.fact h)]⟩
  | some u =>
    let s ← register (← t.fact (.proj ``And 0 h))
    let r ← register (← u.fact (.proj ``And 1 h))
    return ⟨mkApp2 (mkConst ``And) t.type u.type, id, #[s, r]⟩

def pushOr (l r : Test) (either : Expr) (extra : Option Test := none) : M Unit := do
  let s : Split := ⟨← testAlt l none, ← testAlt r extra, either⟩
  modify fun w => { w with splits := w.splits.push s }

/-- Insert a new atom or identify by reducible defeq within a head. -/
def atomP (x : Expr) : M Result := do
  let key := x.getAppFn
  let group := (← get).groups.getD key []
  for i in group do
    let y := (← get).atoms[i]!
    if ← pure (x == y) <||> isDefEq x y then
      return mk i y
  let i := (← get).atoms.size
  if i ≥ 128 then throwError "pairlift: too many atoms"
  modify fun w => { w with atoms := w.atoms.push x, groups := w.groups.insert key (i :: group) }
  return mk i x
where mk i y := (⟨mkH i y oneP zeroP, app ``atom #[y]⟩ : Result)

/-- Quotient, treated directly as a new atom in the nonconstant case. -/
def divide (x : Expr) (num : Option Val) (b : Val) : M Result := do
  match b.r.nf with
  | .c k =>
    let ⟨i, g⟩ ← invCoeff k
    if let some a := num then
      let ⟨p, h⟩ ← mulP a.r.nf i
      return ⟨p, app ``KArith.div #[a.x, b.x, a.r.nf.e, b.r.nf.e, i.e, p.e, a.r.pf, b.r.pf, g, h]⟩
    return ⟨i, app ``KArith.inv #[b.x, b.r.nf.e, i.e, b.r.pf, g]⟩
  | _ =>
    let z : Val := ⟨x, ← atomP x⟩
    let proof := match num with
      | some a => app ``div_split #[a.x, b.x]
      | none => app ``inv_split #[b.x]
    pushOr ⟨← z.mul b, num.getD Val.one, none⟩ ⟨b, Val.zero, none⟩ proof (some ⟨z, Val.zero, none⟩)
    return z.r
where
  invCoeff (k : Coeff) : CoreM Result := do
    if k.q == 0 then return ⟨zeroP, kconst ``inv_z⟩
    let i := Poly.c (makeCoeff k.q⁻¹)
    let r ← mulP (.c k) i
    return ⟨i, app ``KArith.inv_mul #[k.exp, i.e, r.pf]⟩

def lattice (x : Expr) (top : Bool) (a b : Val) : M Result := do
  let z : Val := ⟨x, ← atomP x⟩
  if top then
    push ⟨a, z, false⟩ (ordApp ``max_one #[a.x, b.x])
    push ⟨b, z, false⟩ (ordApp ``max_two #[a.x, b.x])
    pushOr ⟨z, a, false⟩ ⟨z, b, false⟩ (ordApp ``max_either #[a.x, b.x])
  else
    push ⟨z, a, false⟩ (ordApp ``min_one #[a.x, b.x])
    push ⟨z, b, false⟩ (ordApp ``min_two #[a.x, b.x])
    pushOr ⟨a, z, false⟩ ⟨b, z, false⟩ (ordApp ``min_either #[a.x, b.x])
  return z.r

/-- Check the operation function, before its last argument(s). -/
def opCheck (eligible : Bool) (f g : Expr) : M Bool := do
  unless eligible do return false
  let key := (f, g)
  if let some b := (← get).opCache[key]? then return b
  let b ← isDefEq f g
  modify fun w => { w with opCache := w.opCache.insert key b }
  return b

def lattice? (x : Expr) : M (Option (Bool × Expr × Expr)) := do
  let .app f b := x | return none
  if ← opCheck (x.isAppOfArity ``abs 4) f (ord ``absolute) then
    -- use actual Neg.neg, or parser alias
    return some (true, b, app ``Op.neg #[b])
  let .app g a := f | return none
  if ← opCheck (x.isAppOfArity ``Max.max 4) g (ord ``larger) then
    return some (true, a, b)
  if ← opCheck (x.isAppOfArity ``Min.min 4) g (ord ``smaller) then
    return some (false, a, b)
  return none

def numeralP? (x n : Expr) : M (Option Result) := do
  let some k := n.rawNatLit? | return none
  if k == 0 then
    return if ← isDefEq x (kconst ``Op.zero) then some ⟨zeroP, kconst ``zero⟩ else none
  if k == 1 then
    return if ← isDefEq x (kconst ``Op.one) then some ⟨oneP, kconst ``one⟩ else none
  if ← isDefEq x (app ``Op.cast #[n]) then
    let c ← mkCoeff k
    return some ⟨.c c, app ``Code.ofNat #[n]⟩
  return none

/-- Scientific notation, limiting the base-ten power exponent. -/
def scientific? (m s e : Expr) : M (Option Result) := do
  let some n := m.rawNatLit? <|> m.nat? | return none
  let some k := e.rawNatLit? <|> e.nat? | return none
  unless k ≤ 512 && n.log2 ≤ 4096 do return none
  unless (← isDefEq m (mkRawNatLit n)) && (← isDefEq e (mkRawNatLit k)) do return none
  if s.isConstOf ``Bool.true then
    let c ← mkCoeff ((n : Rat) / 10 ^ k)
    let p := mkRawNatLit c.q.num.toNat
    let d := mkRawNatLit (c.q.den - 1)
    return some ⟨.c c, app ``Code.sciTrue #[m, e, p, d, truth]⟩
  else if s.isConstOf ``Bool.false then
    let c ← mkCoeff ((n : Rat) * 10 ^ k)
    return some ⟨.c c, app ``Code.sciFalse #[m, e]⟩
  else return none

def unmask (x : Expr) := x.headBeta.consumeMData

/-- Scalar parser with memoization. -/
partial def parse (x : Expr) : M Val := withIncRecDepth do
  let x := unmask x
  if let some r := (← get).cache[x]? then return ⟨x, r⟩
  checkSystem "pairlift"
  let r ← go x
  modify fun s => { s with cache := s.cache.insert x r }
  return ⟨x, r⟩
where
  go (x : Expr) : M Result := do
    if let some (top, a, b) ← lattice? x then return ← lattice x top (← parse a) (← parse b)
    let .app f b := x | return ← atomP x
    if ← opCheck (x.isAppOfArity ``Neg.neg 3 || x.isAppOfArity ``Op.neg 2) f (kconst ``Op.neg) then
      return ← (← parse b).neg
    if ← opCheck (x.isAppOfArity ``Inv.inv 3) f (kconst ``Op.inv) then
      return ← divide x none (← parse b)
    let .app g a := f | return ← atomP x
    if ← opCheck (x.isAppOfArity ``HAdd.hAdd 6 || x.isAppOfArity ``Add.add 4)
        g (kconst ``Op.add) then
      return ← (← parse a).bin (← parse b) false
    if ← opCheck (x.isAppOfArity ``HMul.hMul 6 || x.isAppOfArity ``Mul.mul 4)
        g (kconst ``Op.mul) then
      return ← (← parse a).bin (← parse b) true
    if ← opCheck (x.isAppOfArity ``HSub.hSub 6 || x.isAppOfArity ``Sub.sub 4)
        g (kconst ``Op.sub) then
      return ← (← parse a).sub (← parse b)
    if ← opCheck (x.isAppOfArity ``HDiv.hDiv 6 || x.isAppOfArity ``Div.div 4)
        g (kconst ``Op.div) then
      return ← divide x (some (← parse a)) (← parse b)
    if x.isAppOfArity ``OfNat.ofNat 3 then
      if let some r ← numeralP? x a then return r
    if x.isAppOfArity ``OfScientific.ofScientific 5 then
      if let .app op m := g then
        if ← opCheck true op (kconst ``Op.sci) then
          if let some r ← scientific? m a b then return r
    if ← opCheck (x.isAppOfArity ``HPow.hPow 6 || x.isAppOfArity ``Pow.pow 5)
        g (kconst ``Op.pow) then
      if let some k := b.nat? then
        if ← pure (decide (k ≤ 128)) <&&> isDefEq b (mkRawNatLit k) then
          let ⟨_, p, h⟩ ← parse a
          let ⟨r, e⟩ ← power p k
          return ⟨r, app ``KArith.pow #[a, b, p.e, r.e, h, e]⟩
    atomP x
  power (p : Poly) (k : Nat) : M Result := do
    if k == 2 then
      let ⟨q, e⟩ ← mulP p p
      pushFact ⟨q, false, ordApp ``mulSelf #[p.e, q.e, e]⟩
      return ⟨q, app ``KArith.pow_sq #[p.e, q.e, e]⟩
    powP p k

/-- Peel top-level lattice comparisons when cheap, even if nested.
Canonical tableau treatment under arithmetic, or once branching. -/
partial def inequality (lhs rhs : Expr) (s : Bool) (h : Expr) : M Unit := withIncRecDepth do
  checkSystem "pairlift"
  let l ← lattice? (unmask lhs)
  let r ← lattice? (unmask rhs)
  if let some (true, a, b) := l then
    let pf := ordApp ``max_upper #[toExpr s, a, b, rhs, h]
    inequality a rhs s (.proj ``And 0 pf)
    inequality b rhs s (.proj ``And 1 pf)
    return
  if let some (false, a, b) := r then
    let pf := ordApp ``min_lower #[toExpr s, a, b, lhs, h]
    inequality lhs a s (.proj ``And 0 pf)
    inequality lhs b s (.proj ``And 1 pf)
    return
  if let some (false, a, b) := l then
    let z ← parse rhs
    pushOr ⟨← parse a, z, s⟩ ⟨← parse b, z, s⟩ (ordApp ``min_upper #[toExpr s, a, b, rhs, h])
    return
  if let some (true, a, b) := r then
    let z ← parse lhs
    pushOr ⟨z, ← parse a, s⟩ ⟨z, ← parse b, s⟩ (ordApp ``max_lower #[toExpr s, a, b, lhs, h])
    return
  push ⟨← parse lhs, ← parse rhs, s⟩ h

/-! ## Front end -/

structure Leaf where
  ty : Expr
  a : Expr
  b : Expr
  strict : Option Bool

def leaf (p : Expr) : MetaM Leaf := do
  if let some (ty, a, b) := p.eq? then return ⟨ty, a, b, none⟩
  let fn := p.getAppFn
  let less := fn.isConstOf ``LE.le
  let gt := fn.isConstOf ``GT.gt
  let ge := fn.isConstOf ``GE.ge
  if less || gt || ge || fn.isConstOf ``LT.lt then
    if let #[ty, _, a, b] := p.getAppArgs then
      if ge || gt then return ⟨ty, b, a, some gt⟩
      else return ⟨ty, a, b, some (!less)⟩
  throwError "pairlift: expected comparison"

def readLeaf (p : Expr) : M Leaf := do
  let p := unmask p
  let r ← leaf p
  unless ← isDefEq r.ty (kconst ``K) do throwError "pairlift: inconsistent types"
  if let some s := r.strict then
    let op :=
      if p.isAppOf ``GE.ge then ord ``geq else if p.isAppOf ``GT.gt then ord ``gta
      else ordApp ``Less #[toExpr s]
    unless ← opCheck true p.appFn!.appFn! op do throwError "pairlift: comparison mismatch"
  return r

def test (p : Expr) : M Test := do
  let r ← readLeaf p
  return ⟨← parse r.a, ← parse r.b, r.strict⟩

def negOf? (p : Expr) : MetaM (Option Expr) := do
  if let some q := p.not? then return some q
  if let some (_, a, b) := p.ne? then return some (← mkEq a b)
  return none

partial def pushHyp (p0 h : Expr) : M Unit := withIncRecDepth do
  checkSystem "pairlift"
  let p := unmask p0
  if let some (a, b) := p.and? then
    pushHyp a (.proj ``And 0 h)
    pushHyp b (.proj ``And 1 h)
  else if p.isAppOfArity ``Or 2 then
    pushOr (← test p.appFn!.appArg!) (← test p.appArg!) h
  else if let some q ← negOf? p then
    let ⟨_, a, b, s⟩ ← readLeaf q
    if let some strict := s then
      inequality b a (!strict) (ordApp ``Less.of_not #[toExpr strict, a, b, h])
    else
      let v ← parse a
      let w ← parse b
      pushOr ⟨v, w, true⟩ ⟨w, v, true⟩ (ordApp ``diseq #[a, b, h])
  else
    let ⟨_, a, b, s⟩ ← readLeaf p
    if let some strict := s then
      inequality a b strict h
    else push ⟨← parse a, ← parse b, none⟩ h

def close : M Expr := do
  -- strict homogeneous normalization
  pushFact (← Fact.natural 1)
  let w ← get
  solve w.atoms w.facts w.active w.splits {}

def proveNot (p : Expr) : M Expr := do
  let h := mkFVar (← mkFreshFVarId)
  pushHyp p h
  let pf ← close
  return .lam `h p (pf.abstract #[h]) .default

def prove (goal : Expr) : M Expr := do
  if goal.isConstOf ``False then close
  else if let some p ← negOf? goal then proveNot p
  else
    return mkApp2 (mkConst ``Classical.byContradiction) goal (← proveNot (mkNot goal))

end

meta section
open Lean Meta Elab Tactic KArith

partial def fieldOf (p : Expr) : MetaM Expr := withIncRecDepth do
  let p := unmask p
  if let some (a, _) := p.and? then return ← fieldOf a
  if p.isAppOfArity ``Or 2 then return ← fieldOf p.appFn!.appArg!
  if let some a ← negOf? p then return ← fieldOf a
  return (← leaf p).ty

def ctxFor (ty : Expr) : MetaM Ctx := do
  let g ← mkAppOptM ``groundFor #[some ty, none, none, none]
  let r := mkAppN (mkConst ``orderedFor) g.getAppArgs
  return ⟨g, r⟩

def script [Ctx] (goal : Expr) (hyps : Array (Expr × Expr)) : M Expr := do
  for (ty, h) in hyps do pushHyp ty h
  prove goal

def invoke (goal : Expr) (hyps : Array Expr) : MetaM Expr := do
  let goal := unmask goal
  let hs ← hyps.mapM fun h => do return (← instantiateMVars (← inferType h), h)
  let p := if goal.isConstOf ``False then hs[0]?.map Prod.fst |>.getD goal else goal
  let _ctx ← ctxFor (← fieldOf p)
  (script goal hs).run' {}

/-- Try to close a comparison goal with polynomial arithmetic.
Use as `pairlift` or `pairlift [h₁, h₂, ...]` (no hypotheses used by
default). For instance in a field `K` (in Type, instances `Field`,
`LinearOrder`, `IsStrictOrderedRing`):

```lean
example (x y : K) : max x y + min x y = x+y := by pairlift
example (x y : K) (h : |x| ≤ 2) (g : |y| ≤ 3.1) :
    |x*y| ≤ 6.2 := by pairlift [h,g]
example (x y : K) : x*y ≤ (x^2+y^2)/2 := by
  pairlift [sq_nonneg (x-y)]
example (x y : K) (h : x ≠ y) : (x-y)/(y-x) = -1 := by pairlift [h]
```

* Hints are proofs of field comparisons (`=`, `≤`, `<`, `≥`, `>`).
  Also negated comparisons (including `≠`), binary `Or` of comparisons,
  and conjunctions of hints.
* Goal a comparison, its negation, or `False`.
* Syntax parsed as for `karith`: basic arithmetic operations,
  numerals (including decimal), literal Nat powers (through 128).
  Also `min`, `max`, `abs`. Nonconstant-denominator `/`, `⁻¹`:
  puts in `z*y=x` or `z=y=0` for atom `z:=x/y`, so may need nonzero
  denominator evidence or other hints. Other atoms matched by head
  and defeq at instances transparency. May need to unfold or
  align expressions first.

Search power: splits on lattice operations and disequalities,
includes nonnegativity of explicit squares (`^ 2`), and does
linear arithmetic with expanded monomials. Crucially can enrich
that system with products of pairs of inequalities. No products of
three. Equations can be multiplied by monomials (in particular,
those occurring in other constraints).

Tips:
* Often need sign or interval hints. E.g. provide `sq_nonneg (x-y)`,
  `abs_nonneg x`, `le_or_gt x y` (branching). Can bridge higher
  degrees by giving intermediate bounds with `have`.
* Avoid complex expansions. Keep hints small. Runtime can degrade
  rapidly as problems grow. In particular, nested abs/min/max and
  variable division can cause exponential branching. Often helps to
  split manually.
-/
scoped syntax "pairlift" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| pairlift $[[$hs,*]]?) => do
  let g ← getMainGoal
  closeMainGoalUsing `pairlift fun goal _ => do
    let hyps ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => elabTerm h none
    let hyps ← hyps.mapM instantiateMVars
    let goal ← instantiateMVars goal
    liftMetaM <| withNewMCtxDepth <| withImplicit do
      let pf ← try invoke goal hyps catch e => throwTacticEx `pairlift g e.toMessageData
      unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
      instantiateMVars pf

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PairLift
