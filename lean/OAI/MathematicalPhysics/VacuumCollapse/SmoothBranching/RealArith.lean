module

public import Mathlib.Basic.Real.Basic
public meta import Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm
public meta import Mathlib.Data.Ineq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real arithmetic tactic

`rarith` is intended as a fast replacement for many uses of
`linarith only`, `ring`, `linear_combination`, etc., on small- to
medium-sized polynomial identities and estimates over ℝ. See its
docstring below for syntax. For example:

```lean
example (x y z : ℝ) : (x+y)*z = x*z + y*z := by rarith

example (x y : ℝ) (h : x = 2*y) : y ≤ x/2 := by rarith [h]

example (x y : ℝ) (h : x ≤ y) : x*y ≤ (x^2 + y^2)/2 := by rarith [h * h]

example (x y : ℝ) (h : x = y) : x^2 = y^2 := by rarith [h * (x+y)]
```

As with `linarith`, we solve for an inconsistent linear combination
(treating monomials as variables). We specialize to ℝ and try to avoid
overheads in the proof production and verification phases:

* Computation of polynomial normal forms produces certificates
  (Lean proofs of equality) at the same time.
* We construct proof terms directly, using small lemmas with explicit
  parameters specialized to this setting.
* The LP solver is Mathlib's sparse Simplex algorithm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! Rational coefficient certificates: signed numerator `p-n`, denominator
`d+1`, all computed on naturals so kernel checks are cheap. -/

structure Code where
  p : Nat
  n : Nat
  d : Nat

namespace Code

def b (x : Code) := x.d + 1
def val (x : Code) : ℝ := (x.p - x.n : ℝ) / x.b

variable (x y z : Code)

lemma b_ne : (x.b : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'

lemma add (h :
    Nat.beq ((x.p * y.b + y.p * x.b) * z.b + z.n * (x.b * y.b))
      ((x.n * y.b + y.n * x.b) * z.b + z.p * (x.b * y.b)) = true) :
    x.val + y.val = z.val := by
  have hh := congrArg (Nat.cast (R := ℝ)) (Nat.eq_of_beq_eq_true h)
  push_cast at hh
  unfold val
  field_simp [x.b_ne, y.b_ne, z.b_ne]
  linarith only [hh]

lemma mul (h :
    Nat.beq ((x.p * y.p + x.n * y.n) * z.b + z.n * (x.b * y.b))
      ((x.p * y.n + x.n * y.p) * z.b + z.p * (x.b * y.b)) = true) :
    x.val * y.val = z.val := by
  have hh := congrArg (Nat.cast (R := ℝ)) (Nat.eq_of_beq_eq_true h)
  push_cast at hh
  unfold val
  field_simp [x.b_ne, y.b_ne, z.b_ne]
  linarith only [hh]

lemma neg (p n d : Nat) : -val ⟨p, n, d⟩ = val ⟨n, p, d⟩ := by
  simp [val, b, ← neg_div]

lemma ofNat (n : Nat) : (n : ℝ) = val ⟨n, 0, 0⟩ := by simp [val, b]

end Code

/-- Horner node `x*p+q`; x a variable, p arbitrary nonzero polynomial,
q arbitrary polynomial in strictly later variables. -/
def H (x p q : ℝ) := x * p + q

local notation "Z" => Code.val ⟨0, 0, 0⟩
local notation "O" => Code.val ⟨1, 0, 0⟩

lemma zero : 0 = Z := by simp [Code.val, Code.b]
lemma one : 1 = O := by simp [Code.val, Code.b]
lemma atom (x : ℝ) : x = H x O Z := by rw [← one, ← zero, H, mul_one, add_zero]

-- Negation (nonzero p implies nonzero -p)

lemma neg_h (x p q u v : ℝ) (e : -p = u) (f : -q = v) : -H x p q = H x u v := by
  rw [← e, ← f, H, H, mul_neg, neg_add]

lemma neg_z : -Z = Z := by rw [← zero, neg_zero]

-- Addition

lemma add_lz (a : ℝ) : Z + a = a := by rw [← zero, zero_add]
lemma add_rz (a : ℝ) : a + Z = a := by rw [← zero, add_zero]

lemma add_equal (x p q r s u v : ℝ) (e : p + r = u) (f : q + s = v) :
    H x p q + H x r s = H x u v := by
  rw [← e, ← f]
  unfold H
  ring

lemma add_equal_cancel (x p q r s v : ℝ) (e : p + r = Z) (f : q + s = v) :
    H x p q + H x r s = v := by
  rw [add_equal _ _ _ _ _ _ _ e f, ← zero, H, mul_zero, zero_add]

lemma add_left (x p q b v : ℝ) (e : q + b = v) : H x p q + b = H x p v := by
  rw [← e, H, H, add_assoc]

lemma add_right (a x r s v : ℝ) (e : a + s = v) : a + H x r s = H x r v := by
  rw [← e, H, H, add_left_comm]

-- Multiplication

lemma mul_lz (b : ℝ) : Z * b = Z := by rw [← zero, zero_mul]
lemma mul_rz (a : ℝ) : a * Z = Z := by rw [← zero, mul_zero]
lemma mul_lo (b : ℝ) : O * b = b := by rw [← one, one_mul]
lemma mul_ro (a : ℝ) : a * O = a := by rw [← one, mul_one]

lemma mul_left (x p q b u v : ℝ) (e : p * b = u) (f : q * b = v) :
    H x p q * b = H x u v := by
  rw [← e, ← f, H, H, add_mul, mul_assoc]

lemma mul_right (a x r s u v : ℝ) (e : a * r = u) (f : a * s = v) :
    a * H x r s = H x u v := by
  rw [← e, ← f, H, H, mul_add, mul_left_comm]

lemma mul_equal (x p q r s a b u v : ℝ)
    (e : p * H x r s = a) (f : q * r = b) (g : a + b = u) (h : q * s = v) :
    H x p q * H x r s = H x u v := by
  rw [← g, ← e, ← f, ← h]
  unfold H
  ring

-- Natural powers

lemma pow_zero' (a : ℝ) : a ^ 0 = O := by rw [pow_zero, one]
lemma pow_one' (a : ℝ) : a ^ 1 = a := pow_one _

lemma pow_succ' (a : ℝ) (n : Nat) (p q : ℝ) (e : a ^ n = p) (f : p * a = q) :
    a ^ (n + 1) = q := by
  rw [pow_succ, e, f]

lemma pow_twice (a : ℝ) (n : Nat) (p q : ℝ) (e : a ^ n = p) (f : p * p = q) :
    a ^ (n + n) = q := by
  rw [pow_add, e, f]

lemma pow_sq (a p : ℝ) (e : a * a = p) : a ^ 2 = p := by rw [pow_two, e]

-- Inverse of a constant

lemma inv_z : Z⁻¹ = Z := by rw [← zero, inv_zero]

lemma inv_mul (a b : ℝ) (e : a * b = O) : a⁻¹ = b :=
  inv_eq_of_mul_eq_one_right (e.trans one.symm)

-- Reassembly

lemma neg (a p q : ℝ) (ha : a = p) (e : -p = q) : -a = q := by rw [ha, e]

lemma add (a b p q r : ℝ) (ha : a = p) (hb : b = q) (e : p + q = r) :
    a + b = r := by rw [ha, hb, e]

lemma sub (a b p q n r : ℝ) (ha : a = p) (hb : b = q) (hn : -q = n) (e : p + n = r) :
    a - b = r := by rw [ha, hb, sub_eq_add_neg, hn, e]

lemma mul (a b p q r : ℝ) (ha : a = p) (hb : b = q) (e : p * q = r) :
    a * b = r := by rw [ha, hb, e]

lemma inv (a p q : ℝ) (ha : a = p) (e : p⁻¹ = q) : a⁻¹ = q := by rw [ha, e]

lemma div (a b p q i r : ℝ) (ha : a = p) (hb : b = q) (hi : q⁻¹ = i) (e : p * i = r) :
    a / b = r := by rw [ha, hb, div_eq_mul_inv, hi, e]

lemma pow (a : ℝ) (n : Nat) (p q : ℝ) (ha : a = p) (e : p ^ n = q) :
    a ^ n = q := by rw [ha, e]

lemma close_eq (a b p : ℝ) (ha : a = p) (hb : b = p) : a = b := ha.trans hb.symm

namespace Op
abbrev add : ℝ → ℝ → ℝ := HAdd.hAdd
abbrev sub : ℝ → ℝ → ℝ := HSub.hSub
abbrev mul : ℝ → ℝ → ℝ := HMul.hMul
abbrev div : ℝ → ℝ → ℝ := HDiv.hDiv
abbrev pow : ℝ → Nat → ℝ := HPow.hPow
abbrev neg : ℝ → ℝ := Neg.neg
abbrev inv : ℝ → ℝ := Inv.inv
abbrev zero : ℝ := 0
abbrev one : ℝ := 1
abbrev cast : Nat → ℝ := Nat.cast
end Op
end
end

/-! ## Polynomial normalization

Over a shared array of atoms, each `Poly` also contains the
corresponding Lean expression of type ℝ (built with `Code.val`
and `H`). Operations return `Result` consisting of a polynomial
and the proof of equality (normal form on RHS).
-/
meta section

open Lean Meta

def app (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args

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
  ⟨q, mkApp (mkConst ``Code.val) code⟩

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
  Poly.h i x p q (mkApp3 (mkConst ``H) x p.e q.e)

def Poly.isZero : Poly → Bool
  | .c k => k.q == 0
  | _ => false
def Poly.isOne : Poly → Bool
  | .c k => k.q == 1
  | _ => false

partial def negP (a : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "RealArith"
  match a with
  | .c k =>
    if k.q == 0 then return ⟨zeroP, mkConst ``neg_z⟩
    return ⟨.c (makeCoeff (-k.q)), app ``Code.neg k.code.getAppArgs⟩
  | .h i x p q _ =>
    let ⟨u, e⟩ ← negP p
    let ⟨v, f⟩ ← negP q
    return ⟨mkH i x u v, app ``neg_h #[x, p.e, q.e, u.e, v.e, e, f]⟩

partial def addP (a b : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "RealArith"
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
  checkSystem "RealArith"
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
`parse` expects terms of type ℝ. When we encounter a familiar head
symbol we check it really is the expected operation via defeq
(using the fixed real-specific `Op` constants).
-/
structure State where
  atoms : Array (Expr × Bool) := #[]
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
    if k.q == 0 then return ⟨zeroP, mkConst ``inv_z⟩
    let b := Poly.c (makeCoeff k.q⁻¹)
    let e ← mulP a b
    return ⟨b, app ``inv_mul #[a.e, b.e, e.pf]⟩
  | _ => atomP (app ``Op.inv #[a.e]) true

def numeralP? (x n : Expr) : M (Option Result) := do
  let some k := n.rawNatLit? | return none
  if k == 0 then
    return if ← isDefEq x (mkConst ``Op.zero) then some ⟨zeroP, mkConst ``zero⟩ else none
  if k == 1 then
    return if ← isDefEq x (mkConst ``Op.one) then some ⟨oneP, mkConst ``one⟩ else none
  if ← isDefEq x (app ``Op.cast #[n]) then
    let c ← mkCoeff k
    return some ⟨.c c, app ``Code.ofNat #[n]⟩
  return none

partial def parse (x : Expr) : M Result := withIncRecDepth do
  checkSystem "RealArith"
  let x := x.headBeta.consumeMData
  if let some r := (← get).cache[x]? then return r
  let r ← go x
  modify fun s => { s with cache := s.cache.insert x r }
  return r
where
  go (x : Expr) : M Result := do
    let .app f b := x | return ← atomP x
    let n := f.getAppFn.constName?.getD .anonymous
    if n == ``Neg.neg && (← isDefEq f (mkConst ``Op.neg)) then
      let ⟨p, hp⟩ ← parse b
      let ⟨q, h⟩ ← negP p
      return ⟨q, app ``neg #[b, p.e, q.e, hp, h]⟩
    if n == ``Inv.inv && (← isDefEq f (mkConst ``Op.inv)) then
      let ⟨p, hp⟩ ← parse b
      let ⟨q, h⟩ ← invP p
      return ⟨q, app ``inv #[b, p.e, q.e, hp, h]⟩
    let .app g a := f | return ← atomP x
    if n == ``OfNat.ofNat then
      if let some r ← numeralP? x a then return r
    if (n == ``HAdd.hAdd || n == ``Add.add) && (← isDefEq g (mkConst ``Op.add)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨r, h⟩ ← addP p q
      return ⟨r, app ``add #[a, b, p.e, q.e, r.e, hp, hq, h]⟩
    if (n == ``HSub.hSub || n == ``Sub.sub) && (← isDefEq g (mkConst ``Op.sub)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨s, hs⟩ ← negP q
      let ⟨r, h⟩ ← addP p s
      return ⟨r, app ``sub #[a, b, p.e, q.e, s.e, r.e, hp, hq, hs, h]⟩
    if (n == ``HMul.hMul || n == ``Mul.mul) && (← isDefEq g (mkConst ``Op.mul)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨r, h⟩ ← mulP p q
      return ⟨r, app ``mul #[a, b, p.e, q.e, r.e, hp, hq, h]⟩
    if (n == ``HDiv.hDiv || n == ``Div.div) && (← isDefEq g (mkConst ``Op.div)) then
      let ⟨p, hp⟩ ← parse a
      let ⟨q, hq⟩ ← parse b
      let ⟨s, hs⟩ ← invP q
      let ⟨r, h⟩ ← mulP p s
      return ⟨r, app ``div #[a, b, p.e, q.e, s.e, r.e, hp, hq, hs, h]⟩
    if (n == ``HPow.hPow || n == ``Pow.pow) && (← isDefEq g (mkConst ``Op.pow)) then
      if let some k := b.nat? then
        if k ≤ 128 && (← isDefEq b (mkRawNatLit k)) then
          let ⟨p, hp⟩ ← parse a
          let ⟨r, h⟩ ← powP p k
          return ⟨r, app ``pow #[a, b, p.e, r.e, hp, h]⟩
    atomP x

end

/-! ## Combinations of inequalities

Each real inequality gives us a polynomial which is positive or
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

abbrev Less : Bool → ℝ → ℝ → Prop
  | true => (· < ·)
  | false => (· ≤ ·)

theorem Less.of_not (s : Bool) (a b : ℝ) : (¬Less s a b) → Less (!s) b a := by
  cases s
  · exact lt_of_not_ge
  · exact le_of_not_gt

theorem Less.of_eq (a b : ℝ) : a = b → a ≤ b := Eq.le
theorem Less.of_eq' (a b : ℝ) : a = b → b ≤ a := Eq.ge
theorem Less.antisymm (a b : ℝ) : a ≤ b → b ≤ a → a = b := le_antisymm

abbrev Good (s : Bool) := Less s 0

lemma eq_mul_right (a b c : ℝ) (h : a = b) : a * c = b * c := by rw [h]

namespace Good

theorem of (s : Bool) (a b p : ℝ) (h : Less s a b) (d : b - a = p) : Good s p := by
  rw [← d]
  cases s
  · exact sub_nonneg.mpr h
  · exact sub_pos.mpr h

theorem add (s t : Bool) (p q r : ℝ) (hp : Good s p) (hq : Good t q) (e : p + q = r) :
    Good (s || t) r := by
  rw [← e]
  cases s <;> cases t
  · exact add_nonneg hp hq
  · exact add_pos_of_nonneg_of_pos hp hq
  · exact add_pos_of_pos_of_nonneg hp hq
  · exact add_pos hp hq

theorem mul (s t : Bool) (p q r : ℝ) (hp : Good s p) (hq : Good t q) (e : p * q = r) :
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
  have hd : 0 < (c.b : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  cases s
  · exact not_le.mpr (div_neg_of_neg_of_pos
      (sub_neg.mpr (Nat.cast_lt.mpr (show c.p < c.n from h'))) hd)
  · exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Nat.cast_le.mpr h')) hd.le)

end Good

end

meta section

open Lean Meta Mathlib.Tactic.Linarith.SimplexAlgorithm

structure Fact where
  strict : Bool
  nf : Poly
  pf : Expr
  deriving Inhabited

namespace Fact

def ofLess (s : Bool) (a b h : Expr) : M Fact := do
  let ⟨p, hp⟩ ← parse b
  let ⟨q, hq⟩ ← parse a
  let ⟨n, hn⟩ ← negP q
  let ⟨r, e⟩ ← addP p n
  let d := app ``sub #[b, a, p.e, q.e, n.e, r.e, hp, hq, hn, e]
  return ⟨s, r, app ``Good.of #[toExpr s, a, b, r.e, h, d]⟩

def posCoeff (q : Rat) : CoreM Fact := do
  unless q > 0 do throwError "expected positive coefficient"
  let k ← mkCoeff q
  return ⟨true, .c k, app ``Good.pos #[k.code, truth]⟩

def add (a b : Fact) : CoreM Fact := do
  let ⟨p, e⟩ ← addP a.nf b.nf
  return ⟨a.strict || b.strict, p, app ``Good.add
    #[toExpr a.strict, toExpr b.strict, a.nf.e, b.nf.e, p.e, a.pf, b.pf, e]⟩

def mul (a b : Fact) : CoreM Fact := do
  let ⟨p, e⟩ ← mulP a.nf b.nf
  return ⟨a.strict && b.strict, p, app ``Good.mul
    #[toExpr a.strict, toExpr b.strict, a.nf.e, b.nf.e, p.e, a.pf, b.pf, e]⟩

def scale (q : Rat) (a : Fact) : CoreM Fact :=
  if q == 1 then pure a else do mul (← posCoeff q) a

def contradiction? (a : Fact) : Option Expr := do
  let .c k := a.nf | none
  guard (k.q < 0 || (k.q == 0 && a.strict))
  return app ``Good.bad #[toExpr a.strict, k.code, truth, a.pf]

end Fact

structure LP where
  rows : Std.HashMap (List Nat) Nat := ∅
  entries : List (Nat × Nat × Rat) := []

partial def LP.insert (col : Nat) (p : Poly) (vars : List Nat) (lp : LP) :
    CoreM LP := withIncRecDepth do
  checkSystem "RealArith"
  match p with
  | .c k =>
    if k.q == 0 then return lp
    let i := lp.rows.getD vars lp.rows.size
    return ⟨lp.rows.insert vars i, (i, col, k.q) :: lp.entries⟩
  | .h i _ a b _ =>
    insert col b vars (← insert col a (i :: vars) lp)

def multipliers (facts : Array Fact) : MetaM (Array Rat) := do
  let mut lp : LP := {}
  let mut strict := #[]
  for i in [:facts.size] do
    let f := facts[i]!
    lp ← lp.insert i f.nf []
    if f.strict then strict := strict.push i
  let A : SparseMatrix lp.rows.size facts.size := ofValues lp.entries
  findPositiveVector A strict.toList

partial def merge (facts : Array Fact) (i j : Nat) : CoreM Fact := do
  if i ≥ j then throwError "empty certificate"
  if i + 1 == j then return facts[i]!
  let k := (i + j) / 2
  Fact.add (← merge facts i k) (← merge facts k j)

def contradiction (facts : Array Fact) : MetaM Expr := do
  for f in facts do
    if let some pf := f.contradiction? then return pf
  let nonconstant := facts.filter fun f => match f.nf with
    | .c _ => false
    | _ => true
  let qs ← multipliers (nonconstant.push (← Fact.posCoeff 1))
  let some q0 := qs.find? (· > 0) | throwError "empty certificate"
  let mut terms := #[]
  for (f, q) in nonconstant.zip qs do
    if q != 0 then
      terms := terms.push (← f.scale (q / q0))
  let result ← merge terms 0 terms.size
  let some pf := result.contradiction? | throwError "invalid certificate"
  return pf

def isReal (ty : Expr) : MetaM Unit := do
  unless ← isDefEq ty (mkConst ``Real) do
    throwError "expected a real comparison"

def mkLess (s : Bool) (a b : Expr) := app ``Less #[toExpr s, a, b]

def readLess (p : Expr) : MetaM (Bool × Expr × Expr) := do
  let (k, ty, a, b) ← p.ineq?
  let s := k matches .lt
  isReal ty
  unless ← withTransparency .default <| isDefEq p (mkLess s a b) do
    throwError "expected a real inequality"
  return (s, a, b)

partial def pushHyp (facts : Array Fact) (p h : Expr) : M (Array Fact) := withIncRecDepth do
  checkSystem "RealArith"
  let p := p.headBeta.consumeMData
  if let some (a, b) := p.and? then
    let facts ← pushHyp facts a (.proj ``And 0 h)
    return ← pushHyp facts b (.proj ``And 1 h)
  if let some (ty, a, b) := p.eq? then
    isReal ty
    let f ← Fact.ofLess false a b (app ``Less.of_eq #[a, b, h])
    let g ← Fact.ofLess false b a (app ``Less.of_eq' #[a, b, h])
    return (facts.push f).push g
  if let some q := p.not? then
    let (s, a, b) ← readLess q
    let f ← Fact.ofLess (!s) b a (app ``Less.of_not #[toExpr s, a, b, h])
    return facts.push f
  let (s, a, b) ← readLess p
  return facts.push (← Fact.ofLess s a b h)

def typeOf (x : Expr) : MetaM Expr := do
  return (← instantiateMVars (← inferType x)).headBeta.consumeMData

def oneFact (h : Expr) : M Fact := do
  let #[f] ← pushHyp #[] (← typeOf h) h | throwError "expected a real inequality factor"
  return f

def pushProduct (facts : Array Fact) (hs : List Expr) : M (Array Fact) := do
  let h :: rest := hs | throwError "empty product"
  let p ← typeOf h
  if rest.isEmpty then return ← pushHyp facts p h
  if let some (ty, a, b) := p.eq? then
    let [c] := rest | throwError "for equality use 'h * (x * y * ...)'"
    isReal ty
    isReal (← typeOf c)
    let hc := app ``eq_mul_right #[a, b, c, h]
    return ← pushHyp facts (← typeOf hc) hc
  let f ← rest.foldlM (fun g h => do g.mul (← oneFact h)) (← oneFact h)
  return facts.push f

-- For inequality goals and negated goals there'll be one λ binder in
-- the resulting proof. While computing the contradiction certificate
-- we refer to that extra hypothesis with a bvar; it appears only
-- in proofs, not inside any of the expressions passed to defeq.

def lam (p body : Expr) := Expr.lam `h p body .default

def solveLess (facts : Array Fact) (s : Bool) (a b : Expr) : M Expr := do
  let f ← Fact.ofLess (!s) b a (.bvar 0)
  let pf ← contradiction (facts.push f)
  return app ``Less.of_not #[toExpr (!s), b, a, lam (mkLess (!s) b a) pf]

def solveNot (facts : Array Fact) (p : Expr) : M Expr := do
  let facts ← pushHyp facts p (.bvar 0)
  return lam p (← contradiction facts)

def solve (goal : Expr) (hyps : Array (List Expr)) : M Expr := do
  let facts ← hyps.foldlM pushProduct #[]
  let goal := goal.headBeta.consumeMData
  if goal.isConstOf ``False then return ← contradiction facts
  if let some p := goal.not? then return ← solveNot facts p
  if let some (ty, a, b) := goal.ne? then
    isReal ty
    return ← solveNot facts (← mkEq a b)
  if let some (ty, a, b) := goal.eq? then
    isReal ty
    let ⟨p, hp⟩ ← parse a
    let ⟨q, hq⟩ ← parse b
    if p.e == q.e then
      return app ``close_eq #[a, b, p.e, hp, hq]
    let hab ← solveLess facts false a b
    let hba ← solveLess facts false b a
    return app ``Less.antisymm #[a, b, hab, hba]
  let (s, a, b) ← readLess goal
  solveLess facts s a b

open Lean.Elab Tactic

/-- Real arithmetic. `rarith [h₁, h₂, ...]` works like `linarith only`
for real comparisons. `rarith` without arguments does not use any
hypotheses; useful e.g. like `ring` to prove polynomial identities.

* Goals: `=`, `≤`, `<`, their negations, or False.
* Hints: proofs of `=`, `≤`, `<`, `¬ _ ≤ _`, `¬ _ < _`, or conjunctions.
  May also use ≥ or > (also in goals).
* Product hints (top-level `*` syntax parsed specially):
  * `h * h' * ...` for inequalities: uses **only** their product
    in the sense of multiplying their (nonnegative) differences.
    E.g. for `a ≤ b` and `c ≤ d` this gives `0 ≤ (b-a)*(d-c)`.
  * `h * c` for an equality: uses the equality multiplied by c (any
    term of type ℝ; use parentheses if c has a top-level `*`).

Treats monomials as independent variables; no automatic positivity
or squaring reasoning. Recognizes standard arithmetic operations
including literal Nat powers (through 128), with ordinary natural
numerals and rational arithmetic. Nonconstant inverses (including
those arising from division) treated as atoms after normalizing
their arguments. Other atoms matched with instances transparency.
May need to unfold or simplify to match polynomial structure.
If no linear certificate is found you'll typically see "Simplex
Algorithm failed".

Prefer a few well-chosen hints. As with `ring`, large polynomial
expansions can be costly. -/
scoped syntax "rarith" (" [" term,* "]")? : tactic

def factors (stx : Term) : List Term := Id.run do
  let mut lhs := stx
  let mut rest := []
  repeat
    let `($a * $b) := lhs | break
    lhs := a
    rest := b :: rest
  return lhs :: rest

elab_rules : tactic
| `(tactic| rarith $[[$hs,*]]?) => do
  let g ← getMainGoal
  closeMainGoalUsing `rarith fun goal _ => do
    let hints := hs.map (·.getElems) |>.getD #[]
    let hyps ← hints.mapM fun stx => (factors stx).mapM (fun (t : Term) => elabTerm t none)
    let hyps ← hyps.mapM (·.mapM instantiateMVars)
    let goal ← instantiateMVars goal
    liftMetaM <| withNewMCtxDepth <| withImplicit do
      let pf ← try
        (solve goal hyps).run' {}
      catch e =>
        throwTacticEx `rarith g e.toMessageData
      unless (← getPostponed).isEmpty do
        throwError "unsolved universe constraint"
      instantiateMVars pf

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
