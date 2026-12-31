module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Directed valuation arithmetic

`dprice [h, ...]` proves estimates, via bound propagation. Intended
for **fixed prices** or prices in **one menu with a common weight**.

For the latter use `dprice hw [h, ...]`, with `hw : 0 < w`
for the positive weight `w : ℝ`. See examples at the end.

* Goals: `Price`, `High`, `Low`, `ExactPrice`, `x ≠ 0` and conjunctions.
* Hints (fully specified proofs): as above. Additionally equalities
  in a priced group, e.g., `x = y-z`. Also simple `valZ` rules as below.
  Use ordinary types, notation and instances.
* Especially useful for prices of differences: e.g., products,
  squares, divisions, etc., of two expressions with matching syntax.
  Tries common rules like
    `valZ (x*y-a*b) ≥ min (valZ (x-a) + valZ y) (valZ a + valZ (y-b))`
  when the question or derivation calls for such an expression.
* Rules for: addition, subtraction, multiplication, division,
  inverses, squares, scalar multiplication, integer numerals,
  `mon`, products and projections. Also some facts like
  valuation of abs, lower bound for natural and integer casts.
  Use the tactic as needed in combination with lemmas, including
  those.

### Prices in ℝ

All real prices in a tactic call must have the form `w * coefficient`
(or zero), or must **all** be plain coefficients. Supports:

* Numerals, decimal literals.
* Slots: cast into ℝ from `m.v q` with `m : Menu` (one menu) and a literal
  valid menu slot `q`.
* Arithmetic: +, -, *, ⁻¹ and / (denominators must be positive).
  A weight atom (if used) occurs only to first power, not in denominators;
  has to behave like an indeterminate with all terms homogeneous.

In `dprice (menu := m) [...]` or `dprice (menu := m) hw [...]`
mode, also supports:
* Coarse slots: cast into ℝ from `c q` with coarse literal `q`.
  Uses agreement with `m`.
* Positive integer power notation with Nat literal exponents 2..256
  (both in the price and in K). In real prices this computes slot
  polynomial expansions, so use small powers or sparse monomials.

Hence arithmetic can compare any two prices it encounters. The
heuristic requires that slot polynomials stay reasonable (similar to
`price`; no huge degrees or coefficients; common denominators *can*
get multiplied).

### Limitations

* Syntax driven, like `zprice`, including unfolding of abbreviations
  and defs tagged `price_def` at the head. Use exposed declarations,
  and consistent spellings (including typeclass instances).
* Estimates by bound propagation, not case splitting or linear
  programming. Think interval arithmetic for the valuations, with
  detection of unequal-valuation pairs (hence no cancellation).
  Does not propagate all directions. Does not handle signs or
  inequality comparisons in K (so for example cannot get lower bounds
  from estimates on sums of squares).
* Only propagates **closed** bounds (and some nonvanishing).
  `High` hypotheses use only the corresponding `Price`
  conclusion, and for `High` goals need to prove a strict gap.
* No algebraic simplifications in general. Handles negation
  and `x-x`, and knows about flipping `x-y` when `y-x` also occurs.
  Feed in arithmetic identities as hints when useful.
* Also accepts hints in the rule language: `=`, `≤` on `EReal`, with
  expressions made from `valZ`, real prices (as above), 0 and ⊤,
  addition, negation and min. Bounds propagate through + and
  negation only in the forward direction; through min in both
  directions when possible. Again, this is incomplete.
* Designed to be fairly fast. Still nontrivial cost (number of
  operations and their difference expressions, complexity
  of formulas and slots, ...). Use small calls with focused hints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra Ultra.Auction ZoomCalc

/-! ## Comparisons on the value scale

The certificates from `Auction` on polynomial inequalities will let
us work at a fixed common scale. Each finite endpoint has the form

      scale × numerator / denominator

where scale is either a given positive weight or one, and numerator
and denominator are polynomials in menu slots.
-/

public section
open Ultra.Grow (Seq)

local notation "Z" => ofInt 0 0
local notation "U" => ofInt 1 0

def Rate (x s : ℝ) (p d : Seq) :=
  0 < s ∧ Ev (0 < d inferInstance ∧ x * d inferInstance = s * p inferInstance)

namespace Rate

theorem add {x s : ℝ} {p d : Seq} {y : ℝ} {q e : Seq}
    {a b n D : Seq}
    (h : Rate x s p d) (k : Rate y s q e)
    (ha : Mults p e a) (hb : Mults q d b) (hn : Adds a b n) (hd : Mults d e D) :
    Rate (x+y) s n D := by
  unfold Mults Adds at *
  subst a b n D
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, k.2] with i hx hy
  change 0 < d i * e i ∧ (x+y) * (d i * e i) = s * (p i * e i + q i * d i)
  refine ⟨mul_pos hx.1 hy.1, ?_⟩
  rw [add_mul, ← mul_assoc x, hx.2, mul_comm (d i), ← mul_assoc y, hy.2,
    mul_assoc, mul_assoc, ← mul_add]

theorem add' {x s : ℝ} {p d : Seq} {y : ℝ} {q n : Seq}
    (h : Rate x s p d) (k : Rate y s q d) (hn : Adds p q n) :
    Rate (x+y) s n d := by
  unfold Adds at hn
  subst n
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, k.2] with i hx hy
  change _ ∧ _ = s * (p i + q i)
  exact ⟨hx.1, by rw [add_mul, mul_add, hx.2, hy.2]⟩

variable {x s : ℝ} {p d : Seq}

theorem scale (s' : ℝ) (hs' : 0 < s') (h : Rate x s Z d) :
    Rate x s' Z d := by
  refine ⟨hs', ?_⟩
  filter_upwards [h.2] with i hx
  simpa [ofInt] using hx

theorem neg {n : Seq} (h : Rate x s p d) (hn : Negs p n) :
    Rate (-x) s n d := by
  unfold Negs at hn
  subst n
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2] with i hx
  exact ⟨hx.1, by rw [neg_mul, hx.2, ← mul_neg]; rfl⟩

theorem mul {y : ℝ} {q e n D : Seq}
    (h : Rate x s p d) (k : Rate y 1 q e)
    (hn : Mults p q n) (hd : Mults d e D) :
    Rate (x*y) s n D := by
  unfold Mults at hn hd
  subst n D
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, k.2] with i hx hy
  change 0 < d i * e i ∧ (x*y) * (d i * e i) = s * (p i * q i)
  exact ⟨mul_pos hx.1 hy.1, by rw [mul_mul_mul_comm, hx.2, hy.2, one_mul, mul_assoc]⟩

theorem inv (h : Rate x 1 p d) (hp : Good p) :
    Rate x⁻¹ 1 d p := by
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, hp] with i hx hp
  rw [one_mul] at hx ⊢
  have hp' := zero_lt_one.trans_le hp
  have hn : x ≠ 0 := left_ne_zero_of_mul (hx.2.symm ▸ hp'.ne')
  exact ⟨hp', by rw [← hx.2, inv_mul_cancel_left₀ hn]⟩

theorem atom (x : ℝ) :
    Rate x 1 (horn (fun _ => x) 1 U Z) U :=
  ⟨one_pos, .of_forall (by simp [horn, ofInt])⟩

theorem nat (n : ℕ) :
    Rate n 1 (ofInt n 0) U :=
  ⟨one_pos, .of_forall (by simp [ofInt])⟩

theorem wt (hw : 0 < x) :
    Rate x x U U :=
  ⟨hw, .of_forall (by simp [ofInt])⟩

theorem zero : Rate 0 1 Z U :=
  by simpa using nat 0

theorem one : Rate 1 1 U U :=
  by simpa using nat 1

theorem sci (n e : ℕ) :
    Rate (OfScientific.ofScientific n true e) 1 (ofInt n 0) (ofInt (Nat.pow 10 e) 0) := by
  refine ⟨one_pos, .of_forall ?_⟩
  simp [ofInt, NNRatCast.ofScientific_eq_ite, NNRat.cast_divNat]

theorem lt {y : ℝ} (h : Rate (y + -x) s p d) (g : Good p) : x < y := by
  obtain ⟨i, ⟨hd, h'⟩, hg⟩ := (h.2.and g).exists
  have hp := mul_pos h.1 (zero_lt_one.trans_le hg)
  rw [← h', ← sub_eq_add_neg] at hp
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hd).mp hp)

theorem eq {y : ℝ} (h : Rate (y + -x) s Z d) : x = y := by
  obtain ⟨i, hd, h'⟩ := h.2.exists
  have : y - x = 0 :=
    (mul_eq_zero.mp (by simpa [ofInt, ← sub_eq_add_neg] using h')).resolve_right hd.ne'
  exact (sub_eq_zero.mp this).symm

theorem swap {y : ℝ} (h : Rate (y*x) s p d) : Rate (x*y) s p d :=
  mul_comm y x ▸ h

theorem div {y : ℝ} (h : Rate (x * y⁻¹) s p d) : Rate (x/y) s p d := by
  rwa [div_eq_mul_inv]

theorem sub {y : ℝ} (h : Rate (x + -y) s p d) : Rate (x-y) s p d := by
  rwa [sub_eq_add_neg]

theorem dPowZero (x : ℝ) : Rate (x^0) 1 U U :=
  pow_zero x ▸ one

theorem dPowOne (h : Rate x s p d) : Rate (x^1) s p d :=
  (pow_one x).symm ▸ h

theorem dPowSplit (i j : ℕ) (h : Rate (x^i*x^j) s p d) :
    Rate (x^(i+j)) s p d := by rwa [pow_add]

end Rate

open Bazaar

variable [Request] [Design] [Forecast]

theorem dRateCoarse (m : Menu) (q : ℚ) (hq : Slot.Coarse q) :
    Rate (c q) 1 (horn (fun _ => m.v q) 1 U Z) U := by
  rw [← m.agree hq]; exact Rate.atom _

theorem lower (m : Menu) (q : ℚ) (h : Menu.Valid q) :
    BigOver (coin (localSrc m) q) Two :=
  let r := rung (localSrc m) q h
  big_trans _ _ _ (Market.gap_one _ r)
    (big_trans _ _ _ (Market.gap_two _ r)
      (big_trans _ _ _ (Market.gap_base _ r) Market.anchor_gap))

theorem gap (m : Menu) (p q : ℚ) (hp : Menu.Valid p) (hq : Menu.Valid q) (h : p < q) :
    BigOver (coin (localSrc m) q) (coin (localSrc m) p) :=
  big_trans _ _ _ (Market.gap_one _ (rung (localSrc m) q hq))
    (big_trans _ _ _ (Market.gap_two _ (rung (localSrc m) q hq)) (Bazaar.gap _ p q hp hq h))

end

/-! ## Certificate generator -/

@[expose] public section
noncomputable section

abbrev r0 : ℝ := 0
abbrev r1 : ℝ := 1
abbrev radd (a b : ℝ) := a+b
abbrev rsub (a b : ℝ) := a-b
abbrev rdiv (a b : ℝ) := a/b
abbrev rnat (n : ℕ) : ℝ := n
abbrev rsci (n e : ℕ) : ℝ := OfScientific.ofScientific n true e
abbrev dPwr (a : ℝ) (n : ℕ) := a^n
abbrev rinv (a : ℝ) := a⁻¹
abbrev rmul (a b : ℝ) := a*b
abbrev rneg (a : ℝ) := -a

theorem p1 : 0 < r1 := one_pos

end
end

meta section

open Lean Meta
open Ultra.Grow (call num)

structure Weight where
  x : Expr := mkConst ``r1
  pos : Expr := mkConst ``p1
  /-- False if default (one) -/
  set : Bool := false
  deriving Inhabited

-- A real expression `x`, its canonical form (weight and integer
-- polynomial numerator/denominator), and a proof of `Rate`.

structure Cash where
  x : Expr
  w : Weight := {}
  p : H
  d : H := H.one
  pf : Expr
  deriving Inhabited

structure Money where
  menuMode : Bool := false
  /-- [Request] [Design] [Forecast], menu -/
  m? : Option (Array Expr) := none
  w : Weight := {}
  keys : Std.HashMap Nat Rat := {}
  keyCache : Std.HashMap Expr Rat := {}
  parsed : Std.HashMap Expr Cash := {}
  cmp : Std.HashMap (Expr × Expr) Ordering := {}

def rank (q : Rat) : Nat :=
  -- order embedding for the admissible keys
  (q.num.toNat <<< 131075) / q.den + 1

def hierarchy (s : Money) : Hierarchy where
  size := 0
  gap x y :=
    let q := s.keys[x.id]!
    let args := s.m?.get!
    if y.id == 0 then
      call ``lower (args ++ #[Market.keyExpr q, valid q])
    else
      let p := s.keys[y.id]!
      call ``gap (args ++ #[Market.keyExpr p, Market.keyExpr q, valid p, valid q, Market.ltProof p q])
where
  valid q := call ``Bazaar.menu_valid #[Market.keyExpr q, Market.validProof q,
    mkConst ``Ultra.Grow.rflTrue]

namespace Cash

def zero : Cash := ⟨mkConst ``r0, {}, .int 0, .int 1, mkConst ``Rate.zero⟩
def one : Cash := ⟨mkConst ``r1, {}, .int 1, .int 1, mkConst ``Rate.one⟩

def neg (a : Cash) : CoreM Cash := do
  let (p, hp) ← a.p.opposite
  return ⟨call ``rneg #[a.x], a.w, p, a.d,
    call ``Rate.neg #[a.x, a.w.x, a.p.e, a.d.e, p.e, a.pf, hp]⟩

/-- If zero. -/
def rescale (a : Cash) (w : Weight) : Cash :=
  { a with w, pf := call ``Rate.scale #[a.x, a.w.x, a.d.e, w.x, w.pos, a.pf] }

def checkH : H → CoreM Unit
  | .int n =>
    if n.natAbs.log2 >= 4096 then throwError "dprice: coefficient too large"
    else pure ()
  | .node _ _ a b _ => do
    checkSystem "dprice coefficient"
    checkH a
    checkH b

def check (a : Cash) : CoreM Unit := do checkH a.p; checkH a.d

def add (a b : Cash) : CoreM Cash := do
  a.check
  b.check
  let mut a := a
  let mut b := b
  if a.w.set != b.w.set then
    if a.p.isZero then a := a.rescale b.w
    else if b.p.isZero then b := b.rescale a.w
    else throwError "dprice: prices not all at the same weight"
  let x := call ``radd #[a.x, b.x]
  let args := #[a.x, a.w.x, a.p.e, a.d.e, b.x, b.p.e]
  if a.d.e == b.d.e then
    let (p, hp) ← a.p.add b.p
    return ⟨x, a.w, p, a.d, call ``Rate.add' (args ++ #[p.e, a.pf, b.pf, hp])⟩
  let (d, hd) ← a.d.mul b.d
  let (u, hu) ← a.p.mul b.d
  let (v, hv) ← b.p.mul a.d
  let (p, hp) ← u.add v
  return ⟨x, a.w, p, d, call ``Rate.add (args ++
    #[b.d.e, u.e, v.e, p.e, d.e, a.pf, b.pf, hu, hv, hp, hd])⟩

def wrap (c : Cash) (name : Name) (x y t : Expr) : Cash :=
  { c with x := t, pf := call name #[x, c.w.x, c.p.e, c.d.e, y, c.pf] }

def mul (a b : Cash) (t : Expr) : CoreM Cash := do
  a.check
  b.check
  let swap := b.w.set
  let (a, b) := if swap then (b, a) else (a, b)
  if b.w.set then throwError "dprice: multiplied the weight twice"
  let (d, hd) ← a.d.mul b.d
  let (p, hp) ← a.p.mul b.p
  let pf := call ``Rate.mul
    #[a.x, a.w.x, a.p.e, a.d.e, b.x, b.p.e, b.d.e, p.e, d.e, a.pf, b.pf, hp, hd]
  let c : Cash := ⟨t, a.w, p, d, pf⟩
  if swap then return c.wrap ``Rate.swap b.x a.x t
  return c

def inv (s : Money) (a : Cash) : CoreM Cash := do
  if a.w.set then throwError "dprice: inverting the weight"
  return ⟨call ``rinv #[a.x], {}, a.d, a.p,
    call ``Rate.inv #[a.x, a.p.e, a.d.e, a.pf, ← a.p.good (hierarchy s)]⟩

def sign : H → Ordering
  | .int n => compare n 0
  | .node _ _ r _ _ => sign r

/-- true: strict, false: equal -/
def cert (s : Money) (a b : Cash) : CoreM (Bool × Expr) := do
  let c ← b.add (← a.neg)
  if c.p.isZero then
    return (false, call ``Rate.eq #[a.x, c.w.x, c.d.e, b.x, c.pf])
  else
    return (true, call ``Rate.lt
      #[a.x, c.w.x, c.p.e, c.d.e, b.x, c.pf, ← c.p.good (hierarchy s)])

def cmp (a b : Cash) : StateRefT Money MetaM Ordering := do
  if a.x == b.x then return .eq
  if let some o := (← get).cmp[(a.x, b.x)]? then return o
  let o := sign (← a.add (← b.neg)).p
  modify fun s => { s with cmp := s.cmp.insert (a.x, b.x) o }
  return o

end Cash

partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := Build.head e
  let some n := e.getAppFn.constName? | return e
  if n == ``Price || n == ``Ne then return e
  let env ← getEnv
  let ab := match env.find? n with
  | some (.defnInfo d) => d.hints.isAbbrev && !env.isProjectionFn n
  | _ => false
  if ab || (unfoldExt.getState env).contains n then
    if let some e' ← delta? e then return ← head e'
  return e

namespace Cash

abbrev M := StateRefT Money MetaM

def key (e : Expr) : M Rat := do
  if let some q := (← get).keyCache[e]? then return q
  let some q ← Market.readKey? e | throwError "dprice: invalid slot key"
  if q > 245 then throwError "dprice: slot outside menu"
  modify fun s => {s with keyCache := s.keyCache.insert e q, keys := s.keys.insert (rank q) q}
  return q

def slot (args : Array Expr) (q : Rat) : M Cash := do
  let args ← match (← get).m? with
    | some as => pure as
    | none => do modify fun s => {s with m? := some args}; pure args
  let v := call ``Menu.v (args.push <| Market.keyExpr q)
  let x := call ``rnat #[v]
  let p := H.var ⟨rank q, mkLambda `i .default (mkConst ``UIdx) x⟩
  return ⟨x, {}, p, H.one, call ``Rate.atom #[x]⟩

def nat (n : Nat) : Cash :=
  ⟨call ``rnat #[num n], {}, .int n, H.one, call ``Rate.nat #[num n]⟩

partial def dpow (a : Cash) (n : Nat) : M Cash := withIncRecDepth do
  if n > 256 then throwError "dprice: power too large"
  let x := call ``dPwr #[a.x, num n]
  if n == 0 then return {one with x, pf := call ``Rate.dPowZero #[a.x]}
  if n == 1 then
    return {a with x, pf := call ``Rate.dPowOne #[a.x, a.w.x, a.p.e, a.d.e, a.pf]}
  let i := if n%2 == 0 then n/2 else n-1
  let j := n-i
  let b ← a.dpow i
  let c ← if i == j then pure b else a.dpow j
  let d ← b.mul c (call ``rmul #[b.x, c.x])
  let pf := call ``Rate.dPowSplit #[a.x, d.w.x, d.p.e, d.d.e, num i, num j, d.pf]
  return {d with x, pf}

partial def parse (e : Expr) : M Cash := withIncRecDepth do
  if let some c := (← get).parsed[e]? then return c
  unless ← isDefEq (← inferType e) (mkConst ``Real) do throwError "dprice: expected real"
  let c ← parse' (← head e)
  unless ← withTransparency .all (fitsDefEq c.x e) do
    throwError "dprice: nonstandard arithmetic (or mixed menus): {e}"
  let c := {c with x := e}
  modify fun s => {s with parsed := s.parsed.insert e c}
  return c
where
  parse' (e : Expr) : M Cash := do
    match_expr (meta := false) e with
    | HAdd.hAdd _ _ _ _ x y => return ← (← parse x).add (← parse y)
    | HSub.hSub _ _ _ _ x y =>
      let c ← (← parse x).add (← (← parse y).neg)
      return c.wrap ``Rate.sub x y (call ``rsub #[x, y])
    | Neg.neg _ _ x => return ← (← parse x).neg
    | HMul.hMul _ _ _ _ x y =>
      return ← (← parse x).mul (← parse y) (call ``rmul #[x, y])
    | HDiv.hDiv _ _ _ _ x y =>
      let a ← parse x; let b ← parse y
      let i ← b.inv (← get)
      let c ← a.mul i (call ``rmul #[x, i.x])
      return c.wrap ``Rate.div x y (call ``rdiv #[x, y])
    | Inv.inv _ _ x =>
      let a ← parse x
      return ← a.inv (← get)
    | HPow.hPow _ _ _ _ x n =>
      if (← get).menuMode then
        if let some i := (n.nat? <|> n.rawNatLit?) then return ← (← parse x).dpow i
    | Nat.cast _ _ x =>
      let x ← head x
      if x.isAppOfArity ``Menu.v 5 then
        return ← slot x.appFn!.getAppArgs (← key x.appArg!)
      if x.isAppOfArity ``Design.c 3 && (← get).menuMode then
        let q ← key x.appArg!
        if q > 200 then throwError "dprice: not coarse"
        let args := (← get).m?.get!
        let k := Market.keyExpr q
        let y := call ``Design.c #[args[0]!, args[1]!, k]
        let pf := call ``dRateCoarse (args ++ #[k, Market.coarseProof q])
        return { (← slot args q) with x := call ``rnat #[y], pf }
      if let some n := x.nat? then return nat n
    | OfNat.ofNat _ n _ =>
      if let some i := n.rawNatLit? then
        return if i == 0 then zero else if i == 1 then one else nat i
    | OfScientific.ofScientific _ _ n b d =>
      if let (some i, some k) := (n.rawNatLit?, d.rawNatLit?) then
        if b.isConstOf ``Bool.true && k ≤ 256 then
          return ⟨call ``rsci #[n, d], {}, .int i, .int (10^k), call ``Rate.sci #[n, d]⟩
    | _ => pure ()
    let w := (← get).w
    if w.set && (← withReducible (isDefEq e w.x)) then
      return ⟨w.x, w, H.one, H.one, call ``Rate.wt #[w.x, w.pos]⟩
    throwError "dprice: unsupported price expression: {e}"

end Cash

end

/-! ## Saturation with two-sided bounds

Nodes are EReal expressions, mostly valuations. We propagate inclusive
lower bounds (finite or top), finite upper bounds, and the fact that a
node is not top. For example, with the node `min x y`:

* lower bounds on both `x` and `y` give a lower bound on `min x y`;
* if in turn we know an upper bound on `min x y` strictly below the
  lower bound on `x`, we can propagate the upper bound onto `y`.

This suffices for both the estimation and non-cancellation directions
of the valuation rule for addition.
-/

@[expose] public section
noncomputable section

namespace E

abbrev fin (x : ℝ) : EReal := x
abbrev top : EReal := ⊤

variable {x y z a b : EReal}

theorem ofEq (h : x = y) : x ≤ y := h.le
theorem ofEq' (h : x = y) : y ≤ x := h.ge
theorem ofLT (h : x < y) : x ≤ y := h.le
theorem refl (x : EReal) : x ≤ x := le_rfl
theorem trans (h : x ≤ y) (k : y ≤ z) : x ≤ z := h.trans k
theorem strict (h : x ≤ y) (k : y < z) : x < z := h.trans_lt k
theorem strict' (h : x < y) (k : y ≤ z) : x < z := h.trans_le k

theorem loMin (h : a ≤ x) (k : a ≤ y) : a ≤ min x y := le_min h k
theorem hiMin (h : min x y ≤ a) (k : a < x) : y ≤ a :=
  (min_le_iff.mp h).resolve_left k.not_ge
theorem hiMin' (h : min x y ≤ a) (k : a < y) : x ≤ a :=
  (min_le_iff.mp h).resolve_right k.not_ge

variable {r s : ℝ}

theorem ltTop (r : ℝ) : fin r < top := EReal.coe_lt_top _
theorem finLt (h : r < s) : fin r < fin s := EReal.coe_lt_coe_iff.mpr h
theorem finLe (h : r = s) : fin r ≤ fin s := EReal.coe_le_coe_iff.mpr h.le

theorem loAdd (h : fin r ≤ x) (k : fin s ≤ y) : fin (r+s) ≤ x+y :=
  (EReal.coe_add r s).le.trans (add_le_add h k)

theorem hiAdd (h : x ≤ fin r) (k : y ≤ fin s) : x+y ≤ fin (r+s) :=
  (add_le_add h k).trans (EReal.coe_add r s).ge

theorem topAdd (h : top ≤ x) (k : fin s ≤ y) : top ≤ x+y :=
  (EReal.top_add_coe s).symm.le.trans (add_le_add h k)

theorem addTop (h : fin r ≤ x) (k : top ≤ y) : top ≤ x+y :=
  add_comm y x ▸ topAdd k h

theorem topTop (h : top ≤ x) (k : top ≤ y) : top ≤ x+y :=
  topAdd h ((ltTop 0).le.trans k)

theorem loNeg (h : x ≤ fin r) : fin (-r) ≤ -x :=
  (EReal.coe_neg r).le.trans (EReal.neg_le_neg_iff.mpr h)
theorem hiNeg (h : fin r ≤ x) : -x ≤ fin (-r) :=
  (EReal.neg_le_neg_iff.mpr h).trans (EReal.coe_neg r).ge

end E
end
end

meta section

open Lean Meta
open Ultra.Grow (call)

/-- A finite endpoint, or top. -/
abbrev End := Option Cash

def End.e (p : End) : Expr :=
  match p with
  | none => mkConst ``E.top
  | some x => call ``E.fin #[x.x]

structure Bound where
  at_ : End
  pf : Expr

structure Node where
  e : Expr
  lo : Option Bound := none
  hi : Option (Cash × Expr) := none
  ltTop : Option Expr := none
  deriving Inhabited

-- Each .le arc carries a proof that the inequality holds,
-- conditional on `< ⊤` guards. Other arcs require the target
-- to be defeq to the operation applied to the sources.

inductive Arc
  | le (x y : Nat) (pf : Expr) (guards : Array Nat)
  | min (x y z : Nat)
  | add (x y z : Nat)
  | neg (x y : Nat)

/-- Bookkeeping for propagation; node ids index the array. -/
structure Graph where
  nodes : Array Node := #[]
  arcs : Array Arc := #[]
  change : Bool := false
  known : Std.HashMap Expr Nat := {}
  buckets : Std.HashMap UInt64 (List Nat) := {}
  hashes : Std.HashMap Expr UInt64 := {}
  todo : Array (Nat × Expr) := #[]

abbrev M := StateRefT Graph Cash.M

def node (i : Nat) : M Node := return (← get).nodes[i]!
def write (i : Nat) (n : Node) : M Unit :=
  modify fun s => {s with nodes := s.nodes.set! i n, change := true}

def arc (a : Arc) : M Unit := modify fun s => {s with arcs := s.arcs.push a}

def End.cmp : End → End → M Ordering
  | none, none => pure .eq
  | some _, none => pure .lt
  | none, some _ => pure .gt
  | some a, some b => liftM (a.cmp b)

def End.cert (a b : End) : M (Bool × Expr) := do
  if a.e == b.e then return (false, call ``E.refl #[a.e])
  let some a := a | throwError "dprice: would need lower bound top"
  let some b := b | return (true, call ``E.ltTop #[a.x])
  let (strict, pf) ← Cash.cert (← getThe Money) a b
  return (strict, call (if strict then ``E.finLt else ``E.finLe) #[a.x, b.x, pf])

def putLo (i : Nat) (p : End) (pf : Expr) : M Unit := do
  let x ← node i
  if let some b := x.lo then
    unless (← b.at_.cmp p) == .lt do return
  write i {x with lo := some ⟨p, pf⟩}

def putHi (i : Nat) (p : Cash) (pf : Expr) : M Unit := do
  let x ← node i
  if let some (q, _) := x.hi then
    unless (← p.cmp q) == .lt do return
  let ht := call ``E.strict #[x.e, End.e (some p), End.e none, pf, call ``E.ltTop #[p.x]]
  write i {x with hi := some (p, pf), ltTop := some ht}

def putLt (i : Nat) (pf : Expr) : M Unit := do
  let x ← node i
  if x.ltTop.isNone then write i {x with ltTop := some pf}

/-- Pick (strict?) lower bound proof at the requested endpoint. -/
def lowerBound (x : Node) (p : End) (lt := false) : M Expr := do
  let some ⟨q, pf⟩ := x.lo | throwError "dprice: no lower bound for {x.e}"
  if !lt && p.e == q.e then return pf
  let (strict, h) ← p.cert q
  if lt && !strict then throwError "dprice: no strict gap"
  let h := if strict && !lt then call ``E.ofLT #[p.e, q.e, h] else h
  return call (if lt then ``E.strict' else ``E.trans) #[p.e, q.e, x.e, h, pf]

def upperBound (x : Node) (p : Cash) : M Expr := do
  let some (q, pf) := x.hi | throwError "dprice: no upper bound for {x.e}"
  if q.x == p.x then return pf
  let (strict, h) ← End.cert (some q) (some p)
  let a := End.e (some q); let b := End.e (some p)
  return call ``E.trans #[x.e, a, b, pf, if strict then call ``E.ofLT #[a, b, h] else h]

def throughMin (x y : Node) (z : Node) (iz ix iy : Nat) : M Unit := do
  if let (some a, some b) := (x.lo, y.lo) then
    let p := if (← a.at_.cmp b.at_) == .gt then b.at_ else a.at_
    if ← improves z p then
      putLo iz p (call ``E.loMin #[x.e, y.e, p.e, ← lowerBound x p, ← lowerBound y p])
  let some (q, hq) := z.hi | return
  pull ix x y ``E.hiMin' q hq
  pull iy y x ``E.hiMin q hq
where
  improves (z : Node) (p : End) : M Bool := do
    let some b := z.lo | return true
    return (← b.at_.cmp p) == .lt
  pull (i : Nat) (me other : Node) (name : Name) (q : Cash) (hq : Expr) : M Unit := do
    let some b := other.lo | return
    if let some (a, _) := me.hi then
      unless (← q.cmp a) == .lt do return
    if (← End.cmp (some q) b.at_) == .lt then
      putHi i q (call name #[x.e, y.e, End.e (some q), hq, ← lowerBound other (some q) true])

def step : Arc → M Unit
  | .le i j pf g => do
    let x ← node i; let y ← node j
    let mut pf := pf
    for k in g do
      let some h := (← node k).ltTop | return
      pf := mkApp pf h
    if let some a := x.lo then
      putLo j a.at_ (call ``E.trans #[a.at_.e, x.e, y.e, a.pf, pf])
    if let some (b, h) := y.hi then
      putHi i b (call ``E.trans #[x.e, y.e, End.e (some b), pf, h])
    if let some h := y.ltTop then
      putLt i (call ``E.strict #[x.e, y.e, End.e none, pf, h])
  | .min i j k => do throughMin (← node i) (← node j) (← node k) k i j
  | .neg i j => do
    let x ← node i
    if let some ⟨some p, h⟩ := x.lo then
      putHi j (← p.neg) (call ``E.hiNeg #[x.e, p.x, h])
    if let some (p, h) := x.hi then
      putLo j (some (← p.neg)) (call ``E.loNeg #[x.e, p.x, h])
  | .add i j k => do
    let x ← node i; let y ← node j
    if let (some (p, h), some (q, g)) := (x.hi, y.hi) then
      putHi k (← p.add q) (call ``E.hiAdd #[x.e, y.e, p.x, q.x, h, g])
    let some ⟨p, h⟩ := x.lo | return
    let some ⟨q, g⟩ := y.lo | return
    match p, q with
    | some p, some q =>
      putLo k (some (← p.add q)) (call ``E.loAdd #[x.e, y.e, p.x, q.x, h, g])
    | some p, none => putLo k none (call ``E.addTop #[x.e, y.e, p.x, h, g])
    | none, some q => putLo k none (call ``E.topAdd #[x.e, y.e, q.x, h, g])
    | none, none => putLo k none (call ``E.topTop #[x.e, y.e, h, g])

def solve : M Unit := do
  let arcs := (← get).arcs.reverse
  for _ in [:32] do
    modify fun s => {s with change := false}
    arcs.forM step
    if !(← get).change then break

end

/-! ## Rules for charges, including paired differences -/

public section
namespace Rule

section

variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] (x y a b : A)

theorem sub_self : valZ (x-x) = ⊤ :=
  valZ_top_iff.mpr (_root_.sub_self _)

theorem sub_flip : valZ (x-y) = valZ (y-x) := by
  rw [← neg_sub y x, valZ_neg]

theorem negD : valZ (-x - -a) = valZ (x-a) := by
  rw [← valZ_neg, neg_sub_neg, neg_sub]

theorem addD : min (valZ (x-a)) (valZ (y-b)) ≤ valZ ((x+y)-(a+b)) := by
  rw [add_sub_add_comm]
  apply le_valZ_add

theorem subD : min (valZ (x-a)) (valZ (y-b)) ≤ valZ ((x-y)-(a-b)) := by
  rw [sub_sub_sub_comm]
  apply le_valZ_sub

end

theorem mulD {A : Type} [Prices A] [Ring A] [PriceGroup A] [PriceMul A] (x y a b : A) :
    min (valZ (x-a) + valZ y) (valZ a + valZ (y-b)) ≤ valZ (x*y - a*b) := by
  rw [← sub_add_sub_cancel (x*y) (a*y) (a*b), ←sub_mul, ←mul_sub]
  exact (min_le_min (le_valZ_mul _ _) (le_valZ_mul _ _)).trans (le_valZ_add _ _)

section

variable {A : Type} [Prices A] [Field A] [PriceGroup A] [PriceMul A] [PriceInv A]
  [PriceFinite A] [PriceOne A] (x y : A)

/-- Symmetric form to make both inference directions accessible. -/
theorem inv :
    (valZ x < ⊤ → valZ x⁻¹ = -valZ x) ∧
    (valZ x < ⊤ → valZ x = -valZ x⁻¹) ∧
    (valZ x⁻¹ < ⊤ → valZ x⁻¹ = -valZ x) ∧
    (valZ x⁻¹ < ⊤ → valZ x = -valZ x⁻¹) := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [valZ_zero]
  · simp [valZ_inv hx]

omit [PriceOne A] in
theorem invD (hx : valZ x < ⊤) (hy : valZ y < ⊤) :
    valZ (x⁻¹-y⁻¹) = (valZ x⁻¹ + valZ y⁻¹) + valZ (x-y) := by
  have a := mt valZ_top_iff.mpr hx.ne
  have b := mt valZ_top_iff.mpr hy.ne
  rw [sub_flip x y, ← valZ_mul, ← valZ_mul, mul_sub,
    mul_assoc, inv_mul_cancel₀ b, mul_one, mul_comm x⁻¹,
    mul_assoc, inv_mul_cancel₀ a, mul_one]

end

theorem divD {A : Type} [Prices A] [Field A] (x y a b : A) :
    valZ (x/y-a/b) = valZ (x*y⁻¹-a*b⁻¹) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]

section

variable {A B : Type} [Prices A] [Prices B]

theorem pairD [Sub A] [Sub B] (x : A) (y : B) (a : A) (b : B) :
    valZ ((x, y)-(a, b)) = min (valZ (x-a)) (valZ (y-b)) :=
  valZ_pair (x-a) (y-b)

theorem fstD [Sub A] [Sub B] (x a : A×B) :
    valZ (x-a) ≤ valZ (x.1-a.1) :=
  le_valZ_fst (x-a)

theorem sndD [Sub A] [Sub B] (x a : A×B) :
    valZ (x-a) ≤ valZ (x.2-a.2) :=
  le_valZ_snd (x-a)

variable [Ring A] [AddCommGroup B] [_root_.Module A B]

theorem smulD [PriceGroup B] [PriceSMul A B]
    (x : A) (y : B) (a : A) (b : B) :
    min (valZ (x-a) + valZ y) (valZ a + valZ (y-b)) ≤ valZ (x • y - a • b) := by
  rw [← sub_add_sub_cancel (x•y) (a•y) (a•b), ←sub_smul, ←smul_sub]
  exact (min_le_min (le_valZ_smul _ _) (le_valZ_smul _ _)).trans (le_valZ_add _ _)

theorem sq (x : A) : valZ (x^2) = valZ (x*x) := by rw [pow_two]

theorem sqD (x a : A) : valZ (x^2-a^2) = valZ (x*x-a*a) := by
  rw [pow_two, pow_two]

theorem cubeD (x y : A) : valZ (x^3-y^3) = valZ (x^2*x-y^2*y) := by
  rw [show 3 = 2+1 from rfl, pow_succ, pow_succ y]

theorem split (x : A) (i j n : ℕ) (h : n = i+j) :
    valZ (x^n) = valZ (x^i*x^j) := by rw [h, pow_add]

theorem splitD (x y : A) (i j n : ℕ) (h : n = i+j) :
    valZ (x^n-y^n) = valZ (x^i*x^j-y^i*y^j) := by rw [h, pow_add, pow_add]

theorem cube (x : A) : valZ (x^3) = valZ (x^2*x) :=
  congrArg _ (pow_succ x 2)

end

section

variable [Zoom]

theorem num (n : ℕ) [n.AtLeastTwo] : valZ (ofNat(n) : K) = 0 :=
  (ZPrice.numeral n).1

end

end Rule

/-! Common specializations, to keep repeated scalar defeq checks cheap. -/

section
variable [Zoom] (x y a b : K)

theorem le_valZ_addK : min (valZ x) (valZ y) ≤ valZ (x+y) :=
  le_valZ_add x y

theorem le_valZ_subK : min (valZ x) (valZ y) ≤ valZ (x-y) :=
  le_valZ_sub x y

theorem addRevK :
    min (valZ (x+y)) (valZ y) ≤ valZ x ∧ min (valZ (x+y)) (valZ x) ≤ valZ y :=
  ZPrice.addRev x y

theorem subRevK :
    min (valZ (x-y)) (valZ y) ≤ valZ x ∧ min (valZ (x-y)) (valZ x) ≤ valZ y :=
  ZPrice.subRev x y

theorem valZ_negK : valZ (-x) = valZ x :=
  valZ_neg x

theorem valZ_mulK : valZ (x*y) = valZ x + valZ y :=
  valZ_mul x y

theorem divFactsK : valZ (x/y) = valZ (x * y⁻¹) :=
  ZPrice.divFacts x y

theorem sub_selfK : valZ (x-x) = ⊤ :=
  Rule.sub_self x

theorem sub_flipK : valZ (x-y) = valZ (y-x) :=
  Rule.sub_flip x y

theorem negDK : valZ (-x - -a) = valZ (x-a) :=
  Rule.negD x a

theorem addDK : min (valZ (x-a)) (valZ (y-b)) ≤ valZ ((x+y)-(a+b)) :=
  Rule.addD x y a b

theorem subDK : min (valZ (x-a)) (valZ (y-b)) ≤ valZ ((x-y)-(a-b)) :=
  Rule.subD x y a b

theorem mulDK :
    min (valZ (x-a) + valZ y) (valZ a + valZ (y-b)) ≤ valZ (x*y - a*b) :=
  Rule.mulD x y a b

theorem invK :
    (valZ x < ⊤ → valZ x⁻¹ = -valZ x) ∧
    (valZ x < ⊤ → valZ x = -valZ x⁻¹) ∧
    (valZ x⁻¹ < ⊤ → valZ x⁻¹ = -valZ x) ∧
    (valZ x⁻¹ < ⊤ → valZ x = -valZ x⁻¹) :=
  Rule.inv x

theorem invDK :
    valZ x < ⊤ → valZ y < ⊤ → valZ (x⁻¹-y⁻¹) = (valZ x⁻¹ + valZ y⁻¹) + valZ (x-y) :=
  Rule.invD x y

theorem divDK : valZ (x/y-a/b) = valZ (x*y⁻¹-a*b⁻¹) :=
  Rule.divD x y a b

theorem sqK : valZ (x^2) = valZ (x*x) :=
  Rule.sq x

theorem sqDK : valZ (x^2-a^2) = valZ (x*x-a*a) :=
  Rule.sqD x a

theorem cubeK : valZ (x^3) = valZ (x^2*x) :=
  Rule.cube x

end

namespace E

theorem fst (x y : EReal) : min x y ≤ x := min_le_left _ _
theorem snd (x y : EReal) : min x y ≤ y := min_le_right _ _

end E
end

/-! ## Expressions -/

@[expose] public section
noncomputable section

abbrev emin (x y : EReal) := min x y
abbrev eadd (x y : EReal) := x + y
abbrev eneg (x : EReal) := -x
abbrev ele (x y : EReal) := x ≤ y
abbrev eltTop (x : EReal) := x < ⊤

end
end

meta section

open Lean Meta
open Ultra.Grow (call)

/-- Cheap fingerprint, computed on explicit arguments; similarly to
zprice, conservatively limits defeq matching. -/
partial def hashKey (e : Expr) : M UInt64 := withIncRecDepth do
  if let some h := (← get).hashes[e]? then return h
  let e' ← head e
  let f := e'.getAppFn
  let mut h := hash f
  if let some n := f.constName? then
    let mut t := (← getConstInfo n).type
    for a in e'.getAppArgs do
      if !t.isForall || t.binderInfo == .default then
        h := mixHash h (← hashKey a)
      if t.isForall then t := t.bindingBody!
    if n == ``OfNat.ofNat && e'.getAppNumArgs >= 2 then
      h := mixHash h (hash (e'.getArg! 1))
  else
    for a in e'.getAppArgs do h := mixHash h (← hashKey a)
  modify fun s => {s with hashes := s.hashes.insert e h}
  return h

def ensureE (e : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType e) (mkConst ``EReal) do
    throwError "dprice: expected EReal"

def guardEq (e x : Expr) : MetaM Unit := do
  unless ← fitsDefEq e x do
    throwError "dprice: nonstandard operation {e} (expected {x})"

-- Intern a valuation expression, finding or creating a node.
-- Composite expressions create the corresponding arcs. `valZ`
-- expressions trigger further rules (through the todo list).

partial def read (e : Expr) : M Nat := withIncRecDepth do
  if let some i := (← get).known[e]? then return i
  ensureE e
  let h ← hashKey e
  let is := (← get).buckets[h]?.getD []
  for i in is do
    let n ← node i
    if ← withImplicit (fitsDefEq n.e e) then
      modify fun s => {s with known := s.known.insert e i}
      return i
  let k := (← get).nodes.size
  modify fun s => {s with
    known := s.known.insert e k
    buckets := s.buckets.insert h (k::is)
    nodes := s.nodes.push { e }}
  let refl := call ``E.refl #[e]
  match_expr (meta := false) ← head e with
  | valZ _ _ x =>
    modify fun s => {s with todo := s.todo.push (k, x)}
  | Top.top _ _ =>
    guardEq e (mkConst ``E.top)
    putLo k none refl
  | OfNat.ofNat _ _ _ =>
    withTransparency .all <| guardEq e (End.e (some Cash.zero))
    putLo k (some Cash.zero) refl
    putHi k Cash.zero refl
  | Real.toEReal x =>
    let a ← Cash.parse x
    putLo k (some a) refl
    putHi k a refl
  | Min.min _ _ x y =>
    let i ← read x; let j ← read y
    guardEq e (call ``emin #[x, y])
    arc (.min i j k)
    arc (.le k i (call ``E.fst #[x, y]) #[])
    arc (.le k j (call ``E.snd #[x, y]) #[])
  | HAdd.hAdd _ _ _ _ x y =>
    let i ← read x; let j ← read y
    guardEq e (call ``eadd #[x, y])
    arc (.add i j k)
  | Neg.neg _ _ x =>
    let i ← read x
    guardEq e (call ``eneg #[x])
    arc (.neg i k)
  | _ => throwError "dprice: unsupported valuation expression {e}"
  return k

-- Parse a rule proof to introduce arcs. Rule variables must already
-- be instantiated. Optional guards are hypotheses `value < ⊤`.
-- Any local proofs opened here must not leak out to arcs involving
-- other rules (in particular we require a syntactically nondependent
-- arrow and lambda-abstract the hypotheses in pf).

partial def lawAux (gs : Array Nat) (hs : Array Expr) (t pf : Expr) : M Unit :=
    withIncRecDepth do
  if t.isForall then
    unless !t.bindingBody!.hasLooseBVars do throwError "dprice: unexpected dependent rule"
    let d := t.bindingDomain!
    unless d.isAppOfArity ``LT.lt 4 do throwError "dprice: expected valuation guard"
    let x := d.getArg! 2
    let i ← read x
    guardEq d (call ``eltTop #[x])
    withLocalDeclD `g d fun h =>
      lawAux (gs.push i) (hs.push h) t.bindingBody! (mkApp pf h)
  else
    match_expr (meta := false) t with
    | And p q =>
      lawAux gs hs p (.proj ``And 0 pf)
      lawAux gs hs q (.proj ``And 1 pf)
    | Eq _ x y =>
      let i ← read x; let j ← read y
      arc (.le i j (← mkLambdaFVars hs (call ``E.ofEq #[x, y, pf])) gs)
      arc (.le j i (← mkLambdaFVars hs (call ``E.ofEq' #[x, y, pf])) gs)
    | LE.le _ _ x y =>
      let i ← read x; let j ← read y
      guardEq t (call ``ele #[x, y])
      arc (.le i j (← mkLambdaFVars hs pf) gs)
    | _ => throwError "dprice: unsupported valuation rule {t}"

def law (pf : Expr) : M Unit := do
  if pf.hasMVar then throwError "dprice: rule not fully instantiated"
  lawAux #[] #[] (← inferType pf >>= instantiateMVars) pf

def tryLaw (make : MetaM Expr) : M Bool := do
  let some pf ← liftM (observing? <| withNewMCtxDepth make)
    | return false
  law pf
  return true

private def scalarTable : Std.HashMap Name Name := .ofList [
  (``le_valZ_add, ``le_valZ_addK),
  (``le_valZ_sub, ``le_valZ_subK),
  (``ZPrice.addRev, ``addRevK),
  (``ZPrice.subRev, ``subRevK),
  (``valZ_neg, ``valZ_negK),
  (``valZ_mul, ``valZ_mulK),
  (``ZPrice.divFacts, ``divFactsK),
  (``Rule.sub_self, ``sub_selfK),
  (``Rule.sub_flip, ``sub_flipK),
  (``Rule.negD, ``negDK),
  (``Rule.addD, ``addDK),
  (``Rule.subD, ``subDK),
  (``Rule.mulD, ``mulDK),
  (``Rule.inv, ``invK),
  (``Rule.invD, ``invDK),
  (``Rule.divD, ``divDK),
  (``Rule.sq, ``sqK),
  (``Rule.sqD, ``sqDK),
  (``Rule.cube, ``cubeK)]

def tryNamed (n : Name) (xs : Array Expr) : M Bool := do
  if let some k := scalarTable[n]? then
    let t ← head (← inferType xs[0]!)
    if t.isAppOfArity ``K 1 &&
        (← xs.allM fun x => return (← head (← inferType x)) == t) then
      law (call k (#[t.appArg!] ++ xs))
      return true
  tryLaw (mkAppM n xs)

def emit (n : Name) (xs : Array Expr) : M Unit :=
  discard <| tryNamed n xs

def emitBest (n k : Name) (xs : Array Expr) : M Unit := do
  unless ← tryNamed n xs do emit k xs

def fill (n : Name) (xs : Array (Option Expr)) : MetaM Expr := do
  let m := (← getConstInfo n).type.getForallBinderNames.length
  mkAppOptM n (xs ++ Array.replicate (m-xs.size) none)

def powIndex (x : Expr) : Option Nat :=
  if x.isAppOfArity ``HPow.hPow 6 then x.appArg!.nat? else none

def emitPow (e : Expr) (xs : Array Expr) : M Unit := do
  if !(← getThe Money).menuMode then return
  let some n := e.nat? | return
  if n == 3 && xs.size == 2 then emit ``Rule.cubeD xs
  if 4 ≤ n && n ≤ 256 then
    let name := if xs.size == 2 then ``Rule.splitD else ``Rule.split
    let k := n/2
    -- Use Nat literals; mkAppM checks types and the constant equality.
    emit name (xs ++ #[toExpr k, toExpr (n-k), toExpr n, ← mkEqRefl (toExpr n)])

def difference (x y : Expr) : M Unit := do
  -- Avoid asking defeq about unrelated terms.
  if (← hashKey x) == (← hashKey y) && (← withImplicit <| fitsDefEq x y) then
    emit ``Rule.sub_self #[x]
    return
  let x ← head x; let y ← head y
  let some n := x.getAppFn.constName? | return
  unless y.isAppOfArity n x.getAppNumArgs do return
  if x.getAppNumArgs == 3 then
    let u := #[x.appArg!, y.appArg!]
    if n == ``Neg.neg then emit ``Rule.negD u
    if n == ``Inv.inv then emit ``Rule.invD u
    if n == ``Prod.fst then emit ``Rule.fstD u
    if n == ``Prod.snd then emit ``Rule.sndD u
  if x.getAppNumArgs == 6 then
    let w := #[x.appFn!.appArg!, x.appArg!, y.appFn!.appArg!, y.appArg!]
    if n == ``HAdd.hAdd then emit ``Rule.addD w
    if n == ``HSub.hSub then emit ``Rule.subD w
    if n == ``HMul.hMul then emit ``Rule.mulD w
    if n == ``HSMul.hSMul then emit ``Rule.smulD w
    if n == ``HDiv.hDiv then emit ``Rule.divD w
    if powIndex x == some 2 && powIndex y == some 2 then
      emit ``Rule.sqD #[x.appFn!.appArg!, y.appFn!.appArg!]
    if n == ``HPow.hPow && powIndex x == powIndex y then
      emitPow x.appArg! #[x.appFn!.appArg!, y.appFn!.appArg!]
  if x.isAppOfArity ``Prod.mk 4 then
    emit ``Rule.pairD #[x.appFn!.appArg!, x.appArg!, y.appFn!.appArg!, y.appArg!]

-- On encountering `valZ e`, introduce rule proofs based on its shape.

def trigger (e : Expr) : M Unit := do
  let e ← head e
  match_expr (meta := false) e with
  | HAdd.hAdd _ _ _ _ x y =>
    emit ``le_valZ_add #[x, y]
    emit ``ZPrice.addRev #[x, y]
  | HSub.hSub _ _ _ _ x y =>
    emit ``le_valZ_sub #[x, y]
    emit ``ZPrice.subRev #[x, y]
    difference x y
  | Neg.neg _ _ x => emit ``valZ_neg #[x]
  | HMul.hMul _ _ _ _ x y => emitBest ``valZ_mul ``le_valZ_mul #[x, y]
  | HSMul.hSMul _ _ _ _ x y => emitBest ``valZ_smul ``le_valZ_smul #[x, y]
  | Inv.inv _ _ x => emit ``Rule.inv #[x]
  | HDiv.hDiv _ _ _ _ x y => emit ``ZPrice.divFacts #[x, y]
  | Prod.mk _ _ x y => emit ``valZ_pair #[x, y]
  | Prod.fst _ _ x => emit ``le_valZ_fst #[x]
  | Prod.snd _ _ x => emit ``le_valZ_snd #[x]
  | HPow.hPow _ _ _ _ x n =>
    emitPow n #[x]
    if n.nat? == some 2 then emit ``Rule.sq #[x]
    if n.nat? == some 3 then emit ``Rule.cube #[x]
  | _root_.abs _ _ _ x => emit ``valZ_abs #[x]
  | K.pi z => law (call ``valZ_pi #[z])
  | K.sin _ x => emit ``le_valZ_sin #[x]
  | K.cos _ x => emit ``le_valZ_cos #[x]
  | KC.ofK _ x => emit ``valZ_ofK #[x]
  | KC.re _ x => emit ``le_valZ_re #[x]
  | KC.im _ x => emit ``le_valZ_im #[x]
  | KC.mk _ x y => emit ``valZ_mk #[x, y]
  | KC.abs _ x => emit ``valZ_absKC #[x]
  | KC.phase _ x => emit ``valZ_phase #[x]
  | KC.wave _ x => emit ``valZ_wave #[x]
  | KC.I z => law (call ``valZ_I #[z])
  | Nat.cast t _ n =>
    discard <| tryLaw (mkAppOptM ``le_valZ_natCast #[some t, none, none, none, none, some n])
  | Int.cast t _ n =>
    discard <| tryLaw (mkAppOptM ``le_valZ_intCast #[some t, none, none, none, none, some n])
  | mon z p =>
    law (call ``valZ_mon #[z, p])
  | OfNat.ofNat t i _ =>
    match i.rawNatLit? with
    | some 0 => discard <| tryLaw (fill ``valZ_zero #[some t])
    | some 1 =>
      unless ← tryLaw (fill ``valZ_one #[some t]) do
        discard <| tryLaw (fill ``le_valZ_one #[some t])
    | some _ =>
      let t ← head t
      if t.isAppOfArity ``K 1 then
        discard <| tryLaw (fill ``Rule.num #[some t.appArg!, some i])
      if t.isAppOfArity ``KC 1 then
        discard <| tryLaw (fill ``ZPrice.numeralKC #[some t.appArg!, some i])
    | _ => pure ()
  | _ => pure ()

def setup : M Unit := do
  let mut i := 0
  repeat
    let some (_, x) := (← get).todo[i]? | break
    if i > 1000 then throwError "dprice: too many terms"
    checkSystem "dprice"
    trigger x
    i := i+1
  let mut seen : Std.HashSet (UInt64 × UInt64) := {}
  for (_, e) in (← get).todo do
    match_expr (meta := false) ← head e with
    | HSub.hSub _ _ _ _ x y =>
      let h ← hashKey x; let k ← hashKey y
      if seen.contains (k, h) then emit ``Rule.sub_flip #[x, y]
      seen := seen.insert (h, k)
    | _ => pure ()

end

public section

variable {A : Type} [Prices A]

theorem nz [AddCommGroup A] [PriceGroup A] (x : A) : x ≠ 0 ↔ valZ x < ⊤ :=
  (not_congr valZ_top_iff.symm).trans lt_top_iff_ne_top.symm

theorem same [AddCommGroup A] [PriceGroup A] (x y : A) (h : x = y) :
    valZ x = valZ y ∧ valZ (x-y) = ⊤ :=
  ⟨congrArg _ h, valZ_top_iff.mpr (sub_eq_zero.mpr h)⟩

theorem eEq {x y : EReal} (h : x ≤ y) (k : y ≤ x) : x = y :=
  le_antisymm h k

end

meta section

open Lean Meta
open Ultra.Grow (call)

-- The two polarities: on a hint input learn the bounds; on the goal
-- get an answer after propagation. We parse the goal before propagation
-- and keep `answer` until the end.

structure Ask where
  learn : Expr → M Unit
  answer : M Expr
  deriving Inhabited

def up (i : Nat) (p : Cash) : Ask where
  learn pf := putHi i p pf
  answer := do upperBound (← node i) p

def down (i : Nat) (p : Cash) (strict : Bool) : Ask where
  learn pf := do
    let a := some p
    let x := (← node i).e
    putLo i a (if strict then call ``E.ofLT #[End.e a, x, pf] else pf)
  answer := do lowerBound (← node i) (some p) strict

def both (i : Nat) (p : Cash) : Ask where
  learn pf := do
    let a := (← node i).e; let b := End.e (some p)
    putLo i (some p) (call ``E.ofEq' #[a, b, pf])
    putHi i p (call ``E.ofEq #[a, b, pf])
  answer := do
    return call ``eEq #[(← node i).e, End.e (some p),
      ← (up i p).answer, ← (down i p false).answer]

def Ask.wrap (a : Ask) (iffPf : Expr) : Ask where
  learn pf := a.learn (mkApp (.proj ``Iff 0 iffPf) pf)
  answer := return mkApp (.proj ``Iff 1 iffPf) (← a.answer)

def finite (i : Nat) : Ask where
  learn := putLt i
  answer := do
    let n ← node i
    let some h := n.ltTop | throwError "dprice: no nonvanishing for {n.e}"
    return h

partial def parseAsk (t : Expr) : M Ask := withIncRecDepth do
  match_expr (meta := false) ← head t with
  | And p q =>
    let a ← parseAsk p; let b ← parseAsk q
    return {
      learn := fun pf => do
        a.learn (.proj ``And 0 pf)
        b.learn (.proj ``And 1 pf)
      answer := return call ``And.intro #[p, q, ← a.answer, ← b.answer] }
  | Price A v p x => rule A v p x ``price_iff_valZ fun i p => down i p false
  | Low A v p x => rule A v p x ``low_iff_valZ up
  | High A v p x => rule A v p x ``high_iff_valZ fun i p => down i p true
  | ExactPrice A v p x => rule A v p x ``exactPrice_iff_valZ both
  | Ne _ x _ =>
    let iffPf ← mkAppM ``nz #[x]
    let ie ← inferType iffPf >>= instantiateMVars
    guardEq t (ie.getArg! 0)
    let i ← read (ie.appArg!.getArg! 2)
    return (finite i).wrap iffPf
  | Eq A x y =>
    if ← isDefEq A (mkConst ``EReal) then return extra
    return { extra with learn := fun pf => do law (← mkAppM ``same #[x, y, pf]) }
  | _ => return extra
where
  rule (A v p x : Expr) (name : Name) (f : Nat → Cash → Ask) : M Ask := do
    let i ← read (call ``valZ #[A, v, x])
    return (f i (← Cash.parse p)).wrap (call name #[A, v, x, p])
  extra : Ask := ⟨law, do throwError "dprice: unsupported goal {t}"⟩

def main (goal : Expr) (hs : Array Expr) : M Expr := do
  let ask ← parseAsk goal
  for h in hs do
    let t ← inferType h >>= instantiateMVars
    if h.hasMVar || t.hasMVar then throwError "dprice: hint has metavariables"
    (← parseAsk t).learn h
  setup
  solve
  ask.answer

end

public abbrev IsWeight (w : ℝ) := 0 < w

meta section

open Lean Meta Elab Tactic

def mkMoney (w : Term) : TacticM Money := do
  let h ← elabTerm w none >>= instantiateMVars
  let t ← inferType h >>= instantiateMVars
  unless !h.hasMVar && !t.hasMVar && t.isAppOfArity ``LT.lt 4 do
    throwError "dprice: expected proof of positive weight"
  guardEq (t.getArg! 0) (mkConst ``Real)
  guardEq t (mkApp (mkConst ``IsWeight) t.appArg!)
  return {w := ⟨t.appArg!, h, true⟩}

def seedMenu (r : Money) (menu : Term) : TacticM Money := do
  let e ← elabTerm menu none >>= instantiateMVars
  let t ← whnf (← instantiateMVars (← inferType e))
  unless !e.hasMVar && !t.hasMVar && t.isAppOfArity ``Menu 3 do
    throwError "dprice: expected a menu"
  return {r with menuMode := true, m? := some (t.getAppArgs.push e)}

def runTac (menu : Option Term) (w : Option Term) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `dprice fun goal _ => do
    let m ← if let some t := w then mkMoney t else pure {}
    let m ← if let some e := menu then seedMenu m e else pure m
    let hs ← hs.mapM fun h => elabTerm h none >>= instantiateMVars
    let goal ← instantiateMVars goal
    if goal.hasMVar then throwError "dprice: goal has metavariables"
    ((main goal hs).run' {}).run' m

end

public meta section

scoped elab &"dprice" "[" hs:term,* "]" : tactic =>
  runTac none none hs.getElems

scoped elab &"dprice" w:term:max "[" hs:term,* "]" : tactic =>
  runTac none (some w) hs.getElems

scoped elab &"dprice" "(" &"menu" ":=" m:term ")" "[" hs:term,* "]" : tactic =>
  runTac (some m) none hs.getElems

scoped elab &"dprice" "(" &"menu" ":=" m:term ")" w:term:max "[" hs:term,* "]" : tactic =>
  runTac (some m) (some w) hs.getElems

end

/-! ## Examples -/

variable [Zoom] {x y a b : K}

example (hx : ExactPrice 0 x) (hy : Price 2 (y-x)) :
    ExactPrice 0 y ∧ High 1 (y⁻¹ - x⁻¹) := by
  dprice [hx, hy]

example [Request] [Design] [Forecast]
    (m : Menu) (w : ℝ) (hw : 0 < w)
    (hx : Price (w * -(m.v 230.02 : ℝ)⁻¹) x)
    (hy : ExactPrice (-w * (m.v 230.08 : ℝ)⁻¹) y)
    (h : Price (w * (m.v 230.01 : ℝ)⁻¹) ((a, b)-(x, y))) :
    Price (w * (0.8 / m.v 230.01)) (a/b - x/y) := by
  dprice hw [hx, hy, h]

example (hx : x ≠ 0) (hi : Price 1 (x⁻¹)) : Low (-1) x := by
  dprice [hx, hi]

example [Request] [Design] [Forecast] (m : Menu) (w : ℝ) (hw : 0 < w)
    (hx : Price (w * -(c 100 : ℝ)^5) x)
    (hy : Price (w * m.v 200) (x-y)) :
    Price (w * (c 200 - 8*(m.v 100 : ℝ)^5)) (x^9 - y^9) := by
  dprice (menu := m) hw [hx, hy]

example [Request] [Design] [Forecast] (_m : Menu) (hx : ExactPrice 1 x) :
    Low (245^80) (x^19) := by
  dprice (menu := _m) [hx]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
