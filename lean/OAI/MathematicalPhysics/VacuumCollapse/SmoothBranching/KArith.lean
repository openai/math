module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Algebra.Module.LinearMap.Defs
public meta import Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm
public meta import Mathlib.Lean.Expr.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Field arithmetic tactic

Adapted from SmoothBranching.RealArith. The interface is similar,
here for char-zero fields and for modules over them.

`karith` is intended as a fast replacement for many uses of
`linarith only`, `ring`, `linear_combination`, etc., on small- to
medium-sized polynomial identities and estimates over K. See its
docstring below for syntax. For example, over an ordered field K:

```lean
example (x y z : K) : (x+y)*z = x*z + y*z := by karith

example (x y : K) (h : x = 2*y) : y ≤ x/2 := by karith [h]

example (x y : K) (h : x ≤ y) : x*y ≤ (x^2 + y^2)/2 := by karith [h * h]

example (x y : K) (h : x = y) : x^2 = y^2 := by karith [h * (x+y)]
```

As with `linarith`, we solve for an inconsistent linear combination
(treating monomials as variables). We try to avoid
overheads in the proof production and verification phases:

* Computation of polynomial normal forms produces certificates
  (Lean proofs of equality) at the same time.
* We construct proof terms directly, using small lemmas with explicit
  parameters specialized to this setting.
* The LP solver is Mathlib's sparse Simplex algorithm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! Bundle the field parameters; the first argument of all field-specific
definitions and lemmas. The ordered version has another argument. -/

class Ground where
  carrier : Type
  [field : Field carrier]
  [char : CharZero carrier]

variable [Ground]

abbrev K := Ground.carrier
attribute [reducible] Ground.field
attribute [local instance] Ground.field Ground.char

class Ordered where
  [order : LinearOrder K]
  [compatible : IsStrictOrderedRing K]

attribute [reducible] Ordered.order

abbrev mkOrdered (R : Type) [Field R] [CharZero R]
    [o : LinearOrder R] [h : IsStrictOrderedRing R] :
    @Ordered (.mk R) := @Ordered.mk (.mk R) o h

/-! Rational coefficient certificates: signed numerator `p-n`, denominator
`d+1`, all computed on naturals so kernel checks are cheap. -/

structure Code where
  p : Nat
  n : Nat
  d : Nat

namespace Code

def b (x : Code) := x.d + 1
def val (x : Code) : K := (x.p - x.n : K) / x.b

variable (x y z : Code)

lemma b_ne : (x.b : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

lemma add (h :
    Nat.beq ((x.p * y.b + y.p * x.b) * z.b + z.n * (x.b * y.b))
      ((x.n * y.b + y.n * x.b) * z.b + z.p * (x.b * y.b)) = true) :
    x.val + y.val = z.val := by
  have hh := congrArg (Nat.cast (R := K)) (Nat.eq_of_beq_eq_true h)
  push_cast at hh
  unfold val
  field_simp [x.b_ne, y.b_ne, z.b_ne]
  linear_combination hh

lemma mul (h :
    Nat.beq ((x.p * y.p + x.n * y.n) * z.b + z.n * (x.b * y.b))
      ((x.p * y.n + x.n * y.p) * z.b + z.p * (x.b * y.b)) = true) :
    x.val * y.val = z.val := by
  have hh := congrArg (Nat.cast (R := K)) (Nat.eq_of_beq_eq_true h)
  push_cast at hh
  unfold val
  field_simp [x.b_ne, y.b_ne, z.b_ne]
  linear_combination hh

lemma neg (p n d : Nat) : -val ⟨p, n, d⟩ = val ⟨n, p, d⟩ := by
  simp [val, b, ← neg_div]

lemma ofNat (n : Nat) : (n : K) = val ⟨n, 0, 0⟩ := by simp [val, b]

lemma sciTrue (m e p d : Nat)
    (h : Nat.beq (m * (d+1)) (p * 10^e) = true) :
    OfScientific.ofScientific m true e = val ⟨p, 0, d⟩ := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat, val]
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))) (b_ne _)]
  rw [show ((p : K) - (0 : Nat)) = p by simp]
  simp only [← Nat.cast_mul]
  exact congrArg _ (Nat.eq_of_beq_eq_true h)

lemma sciFalse (m e : Nat) :
    OfScientific.ofScientific m false e = val ⟨m*10^e, 0, 0⟩ := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true, ← ofNat]
  norm_cast

end Code

/-- Horner node `x*p+q`; x a variable, p arbitrary nonzero polynomial,
q arbitrary polynomial in strictly later variables. -/
def H (x p q : K) := x * p + q

local notation "Z" => Code.val ⟨0, 0, 0⟩
local notation "O" => Code.val ⟨1, 0, 0⟩

lemma zero : 0 = Z := by simp [Code.val, Code.b]
lemma one : 1 = O := by simp [Code.val, Code.b]
lemma atom (x : K) : x = H x O Z := by rw [← one, ← zero, H, mul_one, add_zero]

-- Negation (nonzero p implies nonzero -p)

lemma neg_h (x p q u v : K) (e : -p = u) (f : -q = v) : -H x p q = H x u v := by
  rw [← e, ← f, H, H, mul_neg, neg_add]

lemma neg_z : -Z = Z := by rw [← zero, neg_zero]

-- Addition

lemma add_lz (a : K) : Z + a = a := by rw [← zero, zero_add]
lemma add_rz (a : K) : a + Z = a := by rw [← zero, add_zero]

lemma add_equal (x p q r s u v : K) (e : p + r = u) (f : q + s = v) :
    H x p q + H x r s = H x u v := by
  rw [← e, ← f]
  unfold H
  ring

lemma add_equal_cancel (x p q r s v : K) (e : p + r = Z) (f : q + s = v) :
    H x p q + H x r s = v := by
  rw [add_equal _ _ _ _ _ _ _ e f, ← zero, H, mul_zero, zero_add]

lemma add_left (x p q b v : K) (e : q + b = v) : H x p q + b = H x p v := by
  rw [← e, H, H, add_assoc]

lemma add_right (a x r s v : K) (e : a + s = v) : a + H x r s = H x r v := by
  rw [← e, H, H, add_left_comm]

-- Multiplication

lemma mul_lz (b : K) : Z * b = Z := by rw [← zero, zero_mul]
lemma mul_rz (a : K) : a * Z = Z := by rw [← zero, mul_zero]
lemma mul_lo (b : K) : O * b = b := by rw [← one, one_mul]
lemma mul_ro (a : K) : a * O = a := by rw [← one, mul_one]

lemma mul_left (x p q b u v : K) (e : p * b = u) (f : q * b = v) :
    H x p q * b = H x u v := by
  rw [← e, ← f, H, H, add_mul, mul_assoc]

lemma mul_right (a x r s u v : K) (e : a * r = u) (f : a * s = v) :
    a * H x r s = H x u v := by
  rw [← e, ← f, H, H, mul_add, mul_left_comm]

lemma mul_equal (x p q r s a b u v : K)
    (e : p * H x r s = a) (f : q * r = b) (g : a + b = u) (h : q * s = v) :
    H x p q * H x r s = H x u v := by
  rw [← g, ← e, ← f, ← h]
  unfold H
  ring

-- Natural powers

lemma pow_zero' (a : K) : a ^ 0 = O := by rw [pow_zero, one]
lemma pow_one' (a : K) : a ^ 1 = a := pow_one _

lemma pow_succ' (a : K) (n : Nat) (p q : K) (e : a ^ n = p) (f : p * a = q) :
    a ^ (n + 1) = q := by
  rw [pow_succ, e, f]

lemma pow_twice (a : K) (n : Nat) (p q : K) (e : a ^ n = p) (f : p * p = q) :
    a ^ (n + n) = q := by
  rw [pow_add, e, f]

lemma pow_sq (a p : K) (e : a * a = p) : a ^ 2 = p := by rw [pow_two, e]

-- Inverse of a constant

lemma inv_z : Z⁻¹ = Z := by rw [← zero, inv_zero]

lemma inv_mul (a b : K) (e : a * b = O) : a⁻¹ = b :=
  inv_eq_of_mul_eq_one_right (e.trans one.symm)

-- Reassembly

lemma neg (a p q : K) (ha : a = p) (e : -p = q) : -a = q := by rw [ha, e]

lemma add (a b p q r : K) (ha : a = p) (hb : b = q) (e : p + q = r) :
    a + b = r := by rw [ha, hb, e]

lemma sub (a b p q n r : K) (ha : a = p) (hb : b = q) (hn : -q = n) (e : p + n = r) :
    a - b = r := by rw [ha, hb, sub_eq_add_neg, hn, e]

lemma mul (a b p q r : K) (ha : a = p) (hb : b = q) (e : p * q = r) :
    a * b = r := by rw [ha, hb, e]

lemma inv (a p q : K) (ha : a = p) (e : p⁻¹ = q) : a⁻¹ = q := by rw [ha, e]

lemma div (a b p q i r : K) (ha : a = p) (hb : b = q) (hi : q⁻¹ = i) (e : p * i = r) :
    a / b = r := by rw [ha, hb, div_eq_mul_inv, hi, e]

lemma pow (a : K) (n : Nat) (p q : K) (ha : a = p) (e : p ^ n = q) :
    a ^ n = q := by rw [ha, e]

lemma close_eq (a b p : K) (ha : a = p) (hb : b = p) : a = b := ha.trans hb.symm

namespace Op
abbrev add : K → K → K := HAdd.hAdd
abbrev sub : K → K → K := HSub.hSub
abbrev mul : K → K → K := HMul.hMul
abbrev div : K → K → K := HDiv.hDiv
abbrev pow : K → Nat → K := HPow.hPow
abbrev neg : K → K := Neg.neg
abbrev inv : K → K := Inv.inv
abbrev zero : K := 0
abbrev one : K := 1
abbrev cast : Nat → K := Nat.cast
abbrev sci : Nat → Bool → Nat → K := OfScientific.ofScientific
end Op

lemma eq_mul_right (a b c : K) (h : a = b) : a * c = b * c := by rw [h]

end
end

/-! ## Polynomial normalization

Over a shared array of atoms, each `Poly` also contains the
corresponding Lean expression of type K (built with `Code.val`
and `H`). Operations return `Result` consisting of a polynomial
and the proof of equality (normal form on RHS).
-/
meta section

open Lean Meta

class Ctx where
  ground : Expr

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
  return ⟨q, app (if even then ``pow_twice else ``pow_succ')
    #[a.e, mkRawNatLit m, p.e, q.e, e, f]⟩

/-! ### Atom collection and parsing

`State` is shared within a single tactic invocation.
`parse` expects terms of type K. When we encounter a familiar head
symbol we check it really is the expected operation via defeq
(using the fixed field-specific `Op` constants).
-/
structure State where
  atoms : Array (Expr × Bool) := #[]
  vcache : Std.HashMap Expr Result := ∅
  cache : Std.HashMap Expr Result := ∅

abbrev M := StateRefT State MetaM

def atomP (x : Expr) (isInv := false) : M Result := do
  let atoms := (← get).atoms
  for i in [:atoms.size] do
    let (y, b) := atoms[i]!
    if isInv == b && (x == y || (!isInv && (← isDefEq x y))) then return mk i y
  modify fun s => { s with atoms := s.atoms.push (x, isInv) }
  return mk atoms.size x
where mk i y := (⟨mkH i y oneP zeroP, app ``atom #[y]⟩ : Result)

def invP (a : Poly) : M Result := do
  match a with
  | .c k =>
    if k.q == 0 then return ⟨zeroP, kconst ``inv_z⟩
    let b := Poly.c (makeCoeff k.q⁻¹)
    let e ← mulP a b
    return ⟨b, app ``inv_mul #[a.e, b.e, e.pf]⟩
  | _ => atomP (app ``Op.inv #[a.e]) true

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
    let c ← mkCoeff ((n : Rat) / 10^k)
    let p := mkRawNatLit c.q.num.toNat
    let d := mkRawNatLit (c.q.den - 1)
    return some ⟨.c c, app ``Code.sciTrue #[m, e, p, d, truth]⟩
  else if s.isConstOf ``Bool.false then
    let c ← mkCoeff ((n : Rat) * 10^k)
    return some ⟨.c c, app ``Code.sciFalse #[m, e]⟩
  else return none

partial def parse (x : Expr) : M Result := withIncRecDepth do
  checkSystem "KArith"
  let x := x.headBeta.consumeMData
  if let some r := (← get).cache[x]? then return r
  let r ← go x
  modify fun s => { s with cache := s.cache.insert x r }
  return r
where
  go (x : Expr) : M Result := do
    let .app f b := x | return ← atomP x
    let n := f.getAppFn.constName?.getD .anonymous
    if n == ``Nat.cast || n == ``Op.cast then
      if let some k := b.rawNatLit? <|> b.nat? then
        if (← isDefEq f (kconst ``Op.cast)) && (← isDefEq b (mkRawNatLit k)) then
          return ⟨.c (← mkCoeff k), app ``Code.ofNat #[b]⟩
    if n == ``Neg.neg && (← isDefEq f (kconst ``Op.neg)) then
      let ⟨p, hp⟩ ← parse b
      let ⟨q, h⟩ ← negP p
      return ⟨q, app ``neg #[b, p.e, q.e, hp, h]⟩
    if n == ``Inv.inv && (← isDefEq f (kconst ``Op.inv)) then
      let ⟨p, hp⟩ ← parse b
      let ⟨q, h⟩ ← invP p
      return ⟨q, app ``inv #[b, p.e, q.e, hp, h]⟩
    let .app g a := f | return ← atomP x
    if n == ``OfScientific.ofScientific then
      if let .app op m := g then
        if ← isDefEq op (kconst ``Op.sci) then
          if let some r ← scientific? m a b then return r
    if n == ``OfNat.ofNat then
      if let some r ← numeralP? x a then return r
    if (n == ``HAdd.hAdd || n == ``Add.add) && (← isDefEq g (kconst ``Op.add)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨r, h⟩ ← addP p q
      return ⟨r, app ``add #[a, b, p.e, q.e, r.e, hp, hq, h]⟩
    if (n == ``HSub.hSub || n == ``Sub.sub) && (← isDefEq g (kconst ``Op.sub)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨s, hs⟩ ← negP q
      let ⟨r, h⟩ ← addP p s
      return ⟨r, app ``sub #[a, b, p.e, q.e, s.e, r.e, hp, hq, hs, h]⟩
    if (n == ``HMul.hMul || n == ``Mul.mul) && (← isDefEq g (kconst ``Op.mul)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨r, h⟩ ← mulP p q
      return ⟨r, app ``mul #[a, b, p.e, q.e, r.e, hp, hq, h]⟩
    if (n == ``HDiv.hDiv || n == ``Div.div) && (← isDefEq g (kconst ``Op.div)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨s, hs⟩ ← invP q
      let ⟨r, h⟩ ← mulP p s
      return ⟨r, app ``div #[a, b, p.e, q.e, s.e, r.e, hp, hq, hs, h]⟩
    if (n == ``HPow.hPow || n == ``Pow.pow) && (← isDefEq g (kconst ``Op.pow)) then
      if let some k := b.nat? then
        if k ≤ 128 && (← isDefEq b (mkRawNatLit k)) then
          let ⟨p, hp⟩ ← parse a
          let ⟨r, h⟩ ← powP p k
          return ⟨r, app ``pow #[a, b, p.e, r.e, hp, h]⟩
    atomP x

end

/-! ## Certificates and scalar solver

Simplex solver common to the equality-only and ordered solvers.
-/
meta section

open Lean Meta Mathlib.Tactic.Linarith.SimplexAlgorithm

structure LP where
  rows : Std.HashMap (List Nat) Nat := ∅
  entries : List (Nat × Nat × Rat) := []

partial def LP.insert (col : Nat) (p : Poly) (vars : List Nat) (lp : LP) :
    CoreM LP := withIncRecDepth do
  checkSystem "KArith"
  match p with
  | .c k =>
    if k.q == 0 then return lp
    let i := lp.rows.getD vars lp.rows.size
    return ⟨lp.rows.insert vars i, (i, col, k.q) :: lp.entries⟩
  | .h i _ a b _ =>
    insert col b vars (← insert col a (i :: vars) lp)

def multipliers (facts : Array (Poly × Bool)) : MetaM (Array Rat) := do
  let mut lp : LP := {}
  let mut strict := #[]
  for i in [:facts.size] do
    let f := facts[i]!
    lp ← lp.insert i f.1 []
    if f.2 then strict := strict.push i
  let A : SparseMatrix lp.rows.size facts.size := ofValues lp.entries
  findPositiveVector A strict.toList

partial def merge {Fact : Type} [Inhabited Fact] (plus : Fact → Fact → CoreM Fact)
    (facts : Array Fact) (i j : Nat) : CoreM Fact := do
  if i ≥ j then throwError "empty certificate"
  if i + 1 == j then return facts[i]!
  let k := (i + j) / 2
  plus (← merge plus facts i k) (← merge plus facts k j)

/-- Backend. -/
structure Solver (Fact : Type) where
  pushEq : Array Fact → (a b h : Expr) → M (Array Fact)
  pushOther : Array Fact → (p h : Expr) → M (Array Fact)
  mul : Fact → Fact → M Fact
  contra : Array Fact → M Expr
  solveEq : Array Fact → (a b : Expr) → M Expr
  solveOther : Array Fact → (goal : Expr) → M Expr

variable [Ctx]

def parseSub (a b : Expr) : M Result := do
  let ⟨p, hp⟩ ← parse a
  let ⟨q, hq⟩ ← parse b
  let ⟨n, hn⟩ ← negP q
  let ⟨r, e⟩ ← addP p n
  return ⟨r, app ``sub #[a, b, p.e, q.e, n.e, r.e, hp, hq, hn, e]⟩

def isK (ty : Expr) : MetaM Unit := do
  unless ← isDefEq ty (kconst ``K) do
    throwError "expected a field comparison"

def typeOf (x : Expr) : MetaM Expr := do
  return (← instantiateMVars (← inferType x)).headBeta.consumeMData

-- For inequality goals and negated goals there'll be one λ binder in
-- the resulting proof. While computing the contradiction certificate
-- we refer to that extra hypothesis with a bvar; it appears only
-- in proofs, not inside any of the expressions passed to defeq.

def lam (p body : Expr) := Expr.lam `h p body .default

namespace Solver
variable {Fact : Type} (s : Solver Fact)

partial def pushHyp (facts : Array Fact) (p h : Expr) : M (Array Fact) := withIncRecDepth do
  checkSystem "KArith"
  let p := p.headBeta.consumeMData
  if let some (a, b) := p.and? then
    let facts ← pushHyp facts a (.proj ``And 0 h)
    return ← pushHyp facts b (.proj ``And 1 h)
  if let some (ty, a, b) := p.eq? then
    isK ty
    return ← s.pushEq facts a b h
  s.pushOther facts p h

def oneFact (h : Expr) : M Fact := do
  let #[f] ← s.pushHyp #[] (← typeOf h) h | throwError "expected a field inequality factor"
  return f

def pushProduct (facts : Array Fact) (hs : List Expr) : M (Array Fact) := do
  let h :: rest := hs | throwError "empty product"
  let p ← typeOf h
  if rest.isEmpty then return ← s.pushHyp facts p h
  if let some (ty, a, b) := p.eq? then
    let [c] := rest | throwError "for equality use 'h * (x * y * ...)'"
    isK ty
    isK (← typeOf c)
    let hc := app ``eq_mul_right #[a, b, c, h]
    return ← s.pushHyp facts (← typeOf hc) hc
  let f ← rest.foldlM (fun g h => do s.mul g (← s.oneFact h)) (← s.oneFact h)
  return facts.push f

def solveNot (facts : Array Fact) (p : Expr) : M Expr := do
  let facts ← s.pushHyp facts p (.bvar 0)
  return lam p (← s.contra facts)

def solve (goal : Expr) (hyps : Array (List Expr)) : M Expr := do
  let facts ← hyps.foldlM s.pushProduct #[]
  let goal := goal.headBeta.consumeMData
  if goal.isConstOf ``False then return ← s.contra facts
  if let some p := goal.not? then return ← s.solveNot facts p
  if let some (ty, a, b) := goal.ne? then
    isK ty
    return ← s.solveNot facts (← mkEq a b)
  if let some (ty, a, b) := goal.eq? then
    isK ty
    let ⟨p, hp⟩ ← parse a
    let ⟨q, hq⟩ ← parse b
    if p.e == q.e then
      return app ``close_eq #[a, b, p.e, hp, hq]
    return ← s.solveEq facts a b
  s.solveOther facts goal

end Solver
end

/-! ## Combinations of inequalities

Each field inequality gives us a polynomial which is positive or
nonnegative. A `Fact` pairs such a polynomial with the Lean proof
(of `Good`). We also know that 1 is positive. We seek a linear
combination with:
* nonnegative coefficients;
* at least one positive coefficient of a positive polynomial;
* zero coefficient of every monomial in the result.

Following `linarith`, this uses `findPositiveVector`. For proof
reconstruction we add and scale facts (keeping track of strictness).
We can omit the 1 from this at the price of the result possibly
being negative instead of zero (still yields a contradiction).
-/

@[expose] public section

attribute [local instance] Ground.field Ground.char Ordered.order Ordered.compatible
variable [Ground] [Ordered]

abbrev Less : Bool → K → K → Prop
  | true => (· < ·)
  | false => (· ≤ ·)

theorem Less.of_not (s : Bool) (a b : K) : (¬Less s a b) → Less (!s) b a := by
  cases s
  · exact lt_of_not_ge
  · exact le_of_not_gt

theorem Less.of_eq (a b : K) : a = b → a ≤ b := Eq.le
theorem Less.of_eq' (a b : K) : a = b → b ≤ a := Eq.ge
theorem Less.antisymm (a b : K) : a ≤ b → b ≤ a → a = b := le_antisymm

abbrev Good (s : Bool) := Less s 0

namespace Good

theorem of (s : Bool) (a b p : K) (h : Less s a b) (d : b - a = p) : Good s p := by
  rw [← d]
  cases s
  · exact sub_nonneg.mpr h
  · exact sub_pos.mpr h

theorem add (s t : Bool) (p q r : K) (hp : Good s p) (hq : Good t q) (e : p + q = r) :
    Good (s || t) r := by
  rw [← e]
  cases s <;> cases t
  · exact add_nonneg hp hq
  · exact add_pos_of_nonneg_of_pos hp hq
  · exact add_pos_of_pos_of_nonneg hp hq
  · exact add_pos hp hq

theorem mul (s t : Bool) (p q r : K) (hp : Good s p) (hq : Good t q) (e : p * q = r) :
    Good (s && t) r := by
  rw [← e]
  cases s <;> cases t
  · exact mul_nonneg hp hq
  · exact mul_nonneg hp (le_of_lt hq)
  · exact mul_nonneg (le_of_lt hp) hq
  · exact mul_pos hp hq

theorem pos (c : Code) (h : Nat.ble (c.n + 1) c.p = true) : Good true c.val :=
  div_pos (sub_pos.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h)))
    (Nat.cast_pos.mpr (Nat.succ_pos _))

theorem bad (s : Bool) (c : Code) (h : Nat.ble (c.p + (!s).toNat) c.n = true) :
    ¬Good s c.val := by
  have h' := Nat.le_of_ble_eq_true h
  have hd : 0 < (c.b : K) := Nat.cast_pos.mpr (Nat.succ_pos _)
  cases s
  · exact not_le.mpr (div_neg_of_neg_of_pos
      (sub_neg.mpr (Nat.cast_lt.mpr (show c.p < c.n from h'))) hd)
  · exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Nat.cast_le.mpr h')) hd.le)

end Good

end

meta section

open Lean Meta Mathlib.Tactic.Linarith.SimplexAlgorithm

class OCtx where
  ordered : Expr

variable [Ctx] [OCtx]

def appO (n : Name) (args : Array Expr) := mkAppN (app n #[OCtx.ordered]) args

structure Fact where
  strict : Bool
  nf : Poly
  pf : Expr
  deriving Inhabited

namespace Fact

def ofLess (s : Bool) (a b h : Expr) : M Fact := do
  let ⟨r, d⟩ ← parseSub b a
  return ⟨s, r, appO ``Good.of #[toExpr s, a, b, r.e, h, d]⟩

def posCoeff (q : Rat) : CoreM Fact := do
  unless q > 0 do throwError "expected positive coefficient"
  let k ← mkCoeff q
  return ⟨true, .c k, appO ``Good.pos #[k.code, truth]⟩

def add (a b : Fact) : CoreM Fact := do
  let ⟨p, e⟩ ← addP a.nf b.nf
  return ⟨a.strict || b.strict, p, appO ``Good.add
    #[toExpr a.strict, toExpr b.strict, a.nf.e, b.nf.e, p.e, a.pf, b.pf, e]⟩

def mul (a b : Fact) : CoreM Fact := do
  let ⟨p, e⟩ ← mulP a.nf b.nf
  return ⟨a.strict && b.strict, p, appO ``Good.mul
    #[toExpr a.strict, toExpr b.strict, a.nf.e, b.nf.e, p.e, a.pf, b.pf, e]⟩

def scale (q : Rat) (a : Fact) : CoreM Fact :=
  if q == 1 then pure a else do mul (← posCoeff q) a

def contradiction? (a : Fact) : Option Expr := do
  let .c k := a.nf | none
  guard (k.q < 0 || (k.q == 0 && a.strict))
  return appO ``Good.bad #[toExpr a.strict, k.code, truth, a.pf]

end Fact

def contradiction (facts : Array Fact) : MetaM Expr := do
  for f in facts do
    if let some pf := f.contradiction? then return pf
  let nonconstant := facts.filter fun f => match f.nf with
    | .c _ => false
    | _ => true
  let cols := (nonconstant.push (← Fact.posCoeff 1))
  let qs ← multipliers (cols.map fun f => (f.nf, f.strict))
  let some q0 := qs.find? (· > 0) | throwError "empty certificate"
  let mut terms := #[]
  for (f, q) in nonconstant.zip qs do
    if q != 0 then
      terms := terms.push (← f.scale (q / q0))
  let result ← merge Fact.add terms 0 terms.size
  let some pf := result.contradiction? | throwError "invalid certificate"
  return pf

def mkLess (s : Bool) (a b : Expr) := appO ``Less #[toExpr s, a, b]

def lessArgs (p : Expr) : MetaM (Bool × Expr × Expr × Expr) := do
  let p := p.headBeta.consumeMData
  if let some r := p.lt? then return (true, r)
  if let some r := p.le? then return (false, r)
  if let some (t, _, a, b) := p.app4? ``GT.gt then return (true, t, b, a)
  if let some (t, _, a, b) := p.app4? ``GE.ge then return (false, t, b, a)
  throwError "expected field comparison"

def readLess (p : Expr) : MetaM (Bool × Expr × Expr) := do
  let (s, ty, a, b) ← lessArgs p
  isK ty
  unless ← withTransparency .default <| isDefEq p (mkLess s a b) do
    throwError "expected a field inequality"
  return (s, a, b)

def solveLess (facts : Array Fact) (s : Bool) (a b : Expr) : M Expr := do
  let f ← Fact.ofLess (!s) b a (.bvar 0)
  let pf ← contradiction (facts.push f)
  return appO ``Less.of_not #[toExpr (!s), b, a, lam (mkLess (!s) b a) pf]

def orderSolver : Solver Fact where
  pushEq facts a b h := do
    let f ← Fact.ofLess false a b (appO ``Less.of_eq #[a, b, h])
    let g ← Fact.ofLess false b a (appO ``Less.of_eq' #[a, b, h])
    return (facts.push f).push g
  pushOther facts p h := do
    if let some q := p.not? then
      let (s, a, b) ← readLess q
      let f ← Fact.ofLess (!s) b a (appO ``Less.of_not #[toExpr s, a, b, h])
      return facts.push f
    let (s, a, b) ← readLess p
    return facts.push (← Fact.ofLess s a b h)
  mul a b := a.mul b
  contra facts := contradiction facts
  solveEq facts a b := do
    let hab ← solveLess facts false a b
    let hba ← solveLess facts false b a
    return appO ``Less.antisymm #[a, b, hab, hba]
  solveOther facts goal := do
    let (s, a, b) ← readLess goal
    solveLess facts s a b

end

/-! ## Equality-only solver

When no inequalities appear, no order is needed. Facts are now
vanishing polynomials. To certify vanishing of a target polynomial,
either it is in the linear span of those facts, or 1 is in that span
(contradiction).
-/

@[expose] public section
namespace Vanish
attribute [local instance] Ground.field Ground.char
variable [Ground]

lemma of (a b p : K) (h : a = b) (e : a - b = p) : p = 0 :=
  e.symm.trans (sub_eq_zero.mpr h)

lemma add (p q r : K) (hp : p = 0) (hq : q = 0) (e : p + q = r) : r = 0 := by
  rw [← e, hp, hq, add_zero]

lemma scale (c p q : K) (hp : p = 0) (e : c * p = q) : q = 0 := by
  rw [← e, hp, mul_zero]

lemma neg (p q : K) (hp : p = 0) (e : -p = q) : q = 0 := by
  rw [← e, hp, neg_zero]

lemma vanishes : Code.val ⟨0, 0, 0⟩ = 0 := zero.symm

lemma bad : Code.val ⟨1, 0, 0⟩ ≠ 0 := by
  rw [← one]
  exact one_ne_zero

lemma absurd (p : K) (h : False) : p = 0 := False.elim h

lemma close (a b p : K) (e : a - b = p) (hp : p = 0) : a = b :=
  sub_eq_zero.mp (e.trans hp)

end Vanish
end

meta section

open Lean Meta

structure EqFact where
  nf : Poly
  pf : Expr
  deriving Inhabited

variable [Ctx]

namespace EqFact

def of (a b h : Expr) : M EqFact := do
  let ⟨p, e⟩ ← parseSub a b
  return ⟨p, app ``Vanish.of #[a, b, p.e, h, e]⟩

def add (a b : EqFact) : CoreM EqFact := do
  let ⟨p, e⟩ ← addP a.nf b.nf
  return ⟨p, app ``Vanish.add #[a.nf.e, b.nf.e, p.e, a.pf, b.pf, e]⟩

def scalePoly (c : Poly) (a : EqFact) : CoreM EqFact := do
  if c.isOne then return a
  let ⟨p, e⟩ ← mulP c a.nf
  return ⟨p, app ``Vanish.scale #[c.e, a.nf.e, p.e, a.pf, e]⟩

def scale (q : Rat) (a : EqFact) : CoreM EqFact := do
  if q == -1 then
    let ⟨p, e⟩ ← negP a.nf
    return ⟨p, app ``Vanish.neg #[a.nf.e, p.e, a.pf, e]⟩
  a.scalePoly (.c (← mkCoeff q))

def span (facts : Array EqFact) (p : Poly) : MetaM Expr := do
  if p.isZero then return kconst ``Vanish.vanishes
  for f in facts do
    if p.e == f.nf.e then return f.pf
  -- The columns are -p, fact1, -fact1, fact2, ...
  let mut cols := #[((← negP p).nf, true)]
  for f in facts do
    cols := (cols.push (f.nf, false)).push ((← negP f.nf).nf, false)
  let qs ← multipliers cols
  let coefficient (i : Nat) := qs[i]?.getD 0
  let mut terms := #[]
  for h : i in [:facts.size] do
    let q := coefficient (2*i + 1) - coefficient (2*i + 2)
    if q != 0 then
      terms := terms.push (← facts[i].scale (q / coefficient 0))
  let result ← merge EqFact.add terms 0 terms.size
  unless result.nf.e == p.e do throwError "invalid certificate"
  return result.pf

def contra (facts : Array EqFact) : MetaM Expr := do
  return app ``Vanish.bad #[← span facts oneP]

def prove (facts : Array EqFact) (p : Poly) : MetaM Expr := do
  span facts p <|> do return app ``Vanish.absurd #[p.e, ← contra facts]

end EqFact

def eqSolver : Solver EqFact where
  pushEq facts a b h := do return facts.push (← EqFact.of a b h)
  pushOther _ _ _ := throwError "expected equality"
  mul _ _ := throwError "expected equality"
  contra facts := EqFact.contra facts
  solveEq facts a b := do
    let ⟨p, e⟩ ← parseSub a b
    return app ``Vanish.close #[a, b, p.e, e, ← EqFact.prove facts p]
  solveOther _ _ := throwError "expected equality"

end

/-! ## Scalar solver dispatch -/

meta section

open Lean Meta

partial def inferField (p : Expr) : MetaM Expr := withIncRecDepth do
  let p := p.headBeta.consumeMData
  if let some (a, _) := p.and? then return ← inferField a
  if let some q := p.not? then return ← inferField q
  if let some (ty, _, _) := p.ne? then return ty
  if let some (ty, _, _) := p.eq? then return ty
  let (_, ty, _, _) ← lessArgs p
  return ty

private partial def usesOrder (p : Expr) : CoreM Bool := withIncRecDepth do
  let p := p.headBeta.consumeMData
  if let some (a, b) := p.and? then return (← usesOrder a) || (← usesOrder b)
  if let some q := p.not? then return ← usesOrder q
  return !(p.eq?.isSome || p.ne?.isSome || p.isConstOf ``False)

def mkCtx (ty : Expr) : MetaM Ctx := do
  return ⟨← mkAppOptM ``Ground.mk #[some ty, none, none]⟩

def mkOCtx [Ctx] : MetaM OCtx := do
  return ⟨← mkAppOptM ``mkOrdered (Ctx.ground.getAppArgs.map some ++ #[none, none])⟩

def solve (goal : Expr) (hyps : Array (List Expr)) : MetaM Expr := do
  let ty ← if goal.headBeta.consumeMData.isConstOf ``False then
      let some (h :: _) := hyps[0]? | throwError "no hints"
      inferField (← typeOf h)
    else inferField goal
  let _c ← mkCtx ty
  let needsOrder : List Expr → MetaM Bool
    | h :: _ => do return ← usesOrder (← typeOf h)
    | [] => pure false
  if (← usesOrder goal) || (← hyps.anyM needsOrder) then
    let _o ← mkOCtx
    (orderSolver.solve goal hyps).run' {}
  else
    (eqSolver.solve goal hyps).run' {}

end

/-! ## Module identities

For identities in a vector space, apply an arbitrary linear functional.
Parse the vector terms this way, feeding the equality-only solver.
-/

namespace Vector

@[expose] public section

attribute [local instance] Ground.field Ground.char
variable [Ground]

class Space where
  carrier : Type
  [add : AddCommGroup carrier]
  [module' : Module K carrier]

abbrev mkSpace (R : Type) [Field R] [CharZero R]
    (V : Type) [a : AddCommGroup V] [m : Module R V] :
    @Space (.mk R) := @Space.mk (.mk R) V a m

attribute [reducible] Space.add Space.module'
attribute [local instance] Space.add Space.module'

variable [Space]

abbrev V := Space.carrier
abbrev Functional := V →ₗ[K] K
abbrev pair (l : Functional) (x : V) := l x

lemma ext (x y : V) (h : ∀ l, pair l x = pair l y) : x = y := by
  let b := Module.Free.chooseBasis K V
  apply b.repr.injective
  exact Finsupp.ext fun i => h (b.coord i)

namespace Op
abbrev add : V → V → V := HAdd.hAdd
abbrev sub : V → V → V := HSub.hSub
abbrev smul : K → V → V := HSMul.hSMul
abbrev nsmul : Nat → V → V := HSMul.hSMul
abbrev neg : V → V := Neg.neg
abbrev zero : V := 0
end Op

-- As for scalar parsing, we certify a polynomial normal form.

variable (l : Functional)

lemma zero : l 0 = Code.val ⟨0, 0, 0⟩ := (map_zero l).trans KArith.zero
lemma neg (x : V) (p q : K) (h : l x = p) (e : -p = q) : l (-x) = q := by
  rw [map_neg, h, e]
lemma add (x y : V) (p q r : K) (hx : l x = p) (hy : l y = q) (e : p + q = r) :
    l (x + y) = r := by rw [map_add, hx, hy, e]
lemma sub (x y : V) (p q n r : K) (hx : l x = p) (hy : l y = q)
    (hn : -q = n) (e : p + n = r) :
    l (x - y) = r := by rw [map_sub, hx, hy, sub_eq_add_neg, hn, e]
lemma smul (a : K) (x : V) (p q r : K) (ha : a = p) (hx : l x = q) (e : p * q = r) :
    l (a • x) = r := by rw [map_smul, hx, ha, smul_eq_mul, e]
lemma nsmul (a : Nat) (x : V) (p q r : K) (ha : (a : K) = p)
    (hx : l x = q) (e : p * q = r) :
    l (a • x) = r := by rw [map_nsmul, hx, nsmul_eq_mul, ha, e]

lemma ofEq (x y : V) (p : K) (h : x = y) (e : l (x - y) = p) : p = 0 := by
  rw [← e, h, sub_self, map_zero]

lemma close (x y : V) (p : K) (e : l (x - y) = p) (hp : p = 0) : l x = l y := by
  rw [map_sub] at e
  exact sub_eq_zero.mp (e.trans hp)

end

meta section

open Lean Meta

class VCtx where
  space : Expr

class LCtx where
  functional : Expr

variable [Ctx] [VCtx]

def vconst (n : Name) := app n #[VCtx.space]

variable [LCtx]

def appL (n : Name) (args : Array Expr) := mkAppN (mkApp (vconst n) LCtx.functional) args

def atomV (x : Expr) : M Result := atomP (appL ``pair #[x])

partial def parseV (x : Expr) : M Result := withIncRecDepth do
  checkSystem "KArith"
  let x := x.headBeta.consumeMData
  if let some r := (← get).vcache[x]? then return r
  let r ← go x
  modify fun s => { s with vcache := s.vcache.insert x r }
  return r
where
  go (x : Expr) : M Result := do
    let .app f b := x | return ← atomV x
    let n := f.getAppFn.constName?.getD .anonymous
    if n == ``Neg.neg && (← isDefEq f (vconst ``Op.neg)) then
      let ⟨p, hp⟩ ← parseV b
      let ⟨q, h⟩ ← negP p
      return ⟨q, appL ``neg #[b, p.e, q.e, hp, h]⟩
    if n == ``OfNat.ofNat && (← isDefEq x (vconst ``Op.zero)) then
      return ⟨zeroP, appL ``zero #[]⟩
    let .app g a := f | return ← atomV x
    if (n == ``HAdd.hAdd || n == ``Add.add) && (← isDefEq g (vconst ``Op.add)) then
      let ⟨p, hp⟩ ← parseV a
      let ⟨q, hq⟩ ← parseV b
      let ⟨r, h⟩ ← addP p q
      return ⟨r, appL ``add #[a, b, p.e, q.e, r.e, hp, hq, h]⟩
    if (n == ``HSub.hSub || n == ``Sub.sub || n == ``Op.sub) &&
        (← isDefEq g (vconst ``Op.sub)) then
      let ⟨p, hp⟩ ← parseV a
      let ⟨q, hq⟩ ← parseV b
      let ⟨s, hs⟩ ← negP q
      let ⟨r, h⟩ ← addP p s
      return ⟨r, appL ``sub #[a, b, p.e, q.e, s.e, r.e, hp, hq, hs, h]⟩
    if n == ``HSMul.hSMul || n == ``SMul.smul then
      let isNat ← isDefEq g (vconst ``Op.nsmul)
      if isNat || (← isDefEq g (vconst ``Op.smul)) then
        let ⟨p, hp⟩ ← parse (if isNat then app ``KArith.Op.cast #[a] else a)
        let ⟨q, hq⟩ ← parseV b
        let ⟨r, h⟩ ← mulP p q
        return ⟨r, appL (if isNat then ``nsmul else ``smul) #[a, b, p.e, q.e, r.e, hp, hq, h]⟩
    atomV x

def difference (x y : Expr) : M Result := parseV (mkApp2 (vconst ``Op.sub) x y)

-- Each hint is a vector equality, optionally multiplied by a
-- scalar; or a scalar equality multiplied by a vector.

def hint (hs : List Expr) : M EqFact := do
  let h :: rest := hs | throwError "empty product"
  let some (ty, x, y) := (← typeOf h).eq? | throwError "expected equality"
  if ← isDefEq ty (vconst ``V) then
    let ⟨p, e⟩ ← difference x y
    let f : EqFact := ⟨p, appL ``ofEq #[x, y, p.e, h, e]⟩
    if rest.isEmpty then return f
    let [c] := rest | throwError "parenthesize the coefficient"
    isK (← typeOf c)
    f.scalePoly (← parse c).nf
  else
    isK ty
    let [v] := rest | throwError "multiply by a vector"
    unless ← isDefEq (← typeOf v) (vconst ``V) do throwError "expected vector"
    (← EqFact.of x y h).scalePoly (← parseV v).nf

def pointwise (x y : Expr) (hyps : Array (List Expr)) : M Expr := do
  let facts ← hyps.mapM hint
  let ⟨p, e⟩ ← difference x y
  return appL ``close #[x, y, p.e, e, ← EqFact.prove facts p]

end

meta section

open Lean Meta

def mkVCtx [Ctx] (ty : Expr) : MetaM VCtx := do
  let args := Ctx.ground.getAppArgs.map some ++ #[some ty, none, none]
  return ⟨← mkAppOptM ``mkSpace args⟩

def solveModule (R goal : Expr) (hyps : Array (List Expr)) : MetaM Expr := do
  let some (ty, x, y) := goal.headBeta.consumeMData.eq? | throwError "expected equality"
  let _c ← mkCtx R
  let _v ← mkVCtx ty
  withLocalDeclD `l (vconst ``Functional) fun l => do
    let _l : LCtx := ⟨l⟩
    let pf ← (pointwise x y hyps).run' {}
    return mkApp3 (vconst ``ext) x y (← mkLambdaFVars #[l] pf)

/-- `kmodule K [h₁, h₂, ...]` proves vector identities over a
char-zero field K. Uses the equality-only scalar solver of `karith`.
Parses vector addition, subtraction, negation, zero, and scalar
multiplication by K or ℕ. Hints, with literal `*` syntax:
* `h` a vector equality;
* `h * c` a vector equality times a scalar (parenthesize c if needed);
* `h * v` a scalar equality times a vector.

As for `karith`, looks for a linear combination with rational
coefficients; so use the right factors. E.g.
```lean
example (x y : V) (a b : K) (h : x=y) (e : a=b) :
    a • x = b • y := by kmodule K [h * a, e * y]
```
Both types in Type; intended for distinct vector and scalar types. -/
scoped syntax "kmodule" term:max (" [" term,* "]")? : tactic

end
end Vector

/-! ## Tactics -/

meta section
open scoped KArith.Vector

open Lean Meta
open Lean.Elab Tactic

/-- Field arithmetic. `karith [h₁, h₂, ...]` works like `linarith only`
for field comparisons. `karith` without arguments does not use any
hypotheses; useful e.g. like `ring` to prove polynomial identities.

Works over char-zero fields in Type. For inequalities also
needs LinearOrder and IsStrictOrderedRing.

* Goals: `=`, `≤`, `<`, their negations, or False.
* Hints: proofs of `=`, `≤`, `<`, `¬ _ ≤ _`, `¬ _ < _`, or conjunctions.
  May also use ≥ or > (also in goals).
* Product hints (top-level `*` syntax parsed specially):
  * `h * h' * ...` for inequalities: uses **only** their product
    in the sense of multiplying their (nonnegative) differences.
    E.g. for `a ≤ b` and `c ≤ d` this gives `0 ≤ (b-a)*(d-c)`.
  * `h * c` for an equality: uses the equality multiplied by c (any
    term of type K; use parentheses if c has a top-level `*`).

Treats monomials as independent variables; no automatic positivity
or squaring reasoning. Recognizes standard arithmetic operations
including literal Nat powers (through 128), with ordinary natural
numerals, decimals, and rational arithmetic. Nonconstant inverses (including
those arising from division) treated as atoms after normalizing
their arguments. Other atoms matched with instances transparency.
May need to unfold or simplify to match polynomial structure.
If no linear certificate is found you'll typically see "Simplex
Algorithm failed".

Prefer a few well-chosen hints. As with `ring`, large polynomial
expansions can be costly. -/
scoped syntax "karith" (" [" term,* "]")? : tactic

def factors (stx : Term) : List Term := Id.run do
  let mut lhs := stx
  let mut rest := []
  repeat
    let `($a * $b) := lhs | break
    lhs := a
    rest := b :: rest
  return lhs :: rest

def evalTactic (name : Name) (R : Option Term) (hints : Array Term) : TacticM Unit := do
  let g ← getMainGoal
  closeMainGoalUsing name fun goal _ => do
    let R ← R.mapM fun t => elabTerm t (some (mkSort .one))
    let hyps ← hints.mapM fun stx => (factors stx).mapM (fun (t : Term) => elabTerm t none)
    let hyps ← hyps.mapM (·.mapM instantiateMVars)
    let goal ← instantiateMVars goal
    liftMetaM <| withNewMCtxDepth <| withImplicit do
      let pf ← try
        if let some ty := R then
          Vector.solveModule (← instantiateMVars ty) goal hyps
        else solve goal hyps
      catch e =>
        throwTacticEx name g e.toMessageData
      unless (← getPostponed).isEmpty do
        throwError "unsolved universe constraint"
      instantiateMVars pf

elab_rules : tactic
| `(tactic| karith $[[$hs,*]]?) =>
  evalTactic `karith none (hs.map (·.getElems) |>.getD #[])
| `(tactic| kmodule $k $[[$hs,*]]?) =>
  evalTactic `kmodule (some k) (hs.map (·.getElems) |>.getD #[])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
