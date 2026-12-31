module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rules to bound expressions by powers

Used by `power_bound`. An upper exponent for a quantity `x` bounds its norm:
`‖x‖ ≤ B ^ a`. A lower exponent for a real quantity `x` implies a
positive lower bound: `B ^ a ≤ x`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- Base for comparing powers. Summing costs a slack `s` in exponent. -/
structure PowBase (B s : ℝ) : Prop where
  one_lt : 1 < B
  two_le : 2 ≤ B ^ s

lemma PowBase.pos {B s : ℝ} (h : PowBase B s) : 0 < B :=
  zero_lt_one.trans h.one_lt

lemma PowBase.rpow_pos {B s : ℝ} (h : PowBase B s) (a : ℝ) : 0 < B ^ a :=
  Real.rpow_pos_of_pos h.pos a

lemma PowBase.one {B : ℝ} (h : 2 ≤ B) : PowBase B 1 :=
  ⟨one_lt_two.trans_le h, by rwa [Real.rpow_one]⟩

namespace PowerBound

variable {B s : ℝ}

@[expose] def High (_h : PowBase B s) {E : Type*} [Norm E] (x : E) (a : ℝ) :=
  ‖x‖ ≤ B ^ a

@[expose] def Low (_h : PowBase B s) (x a : ℝ) :=
  B ^ a ≤ x

variable {h : PowBase B s} {x y a b : ℝ}

lemma High.le (hx : High h x a) : x ≤ B ^ a :=
  (le_abs_self x).trans hx

lemma Low.pos (hx : Low h x a) : 0 < x :=
  (h.rpow_pos _).trans_le hx

lemma finish_le (h : PowBase B s) (hx : High h x a) (hy : Low h y b)
    (hab : a ≤ b) : x ≤ y :=
  hx.le.trans <| (Real.rpow_le_rpow_of_exponent_le h.one_lt.le hab).trans hy

lemma finish_lt (h : PowBase B s) (hx : High h x a) (hy : Low h y b)
    (hab : a < b) : x < y :=
  hx.le.trans_lt <| (Real.rpow_lt_rpow_of_exponent_lt h.one_lt hab).trans_le hy

lemma upper {E : Type*} [Norm E] {x : E} (hxy : ‖x‖ ≤ y) (hy : High h y b) :
    High h x b :=
  hxy.trans hy.le

lemma signed (hxy : x ≤ y) (hy : High h y b) (hx : 0 ≤ x) :
    High h x b := upper ((abs_of_nonneg hx).le.trans hxy) hy

lemma lower (hxy : x ≤ y) (hx : Low h x a) :
    Low h y a := le_trans hx hxy

lemma high_base (h : PowBase B s) : High h B 1 :=
  le_of_eq <| (abs_of_pos h.pos).trans (Real.rpow_one _).symm

lemma low_base (h : PowBase B s) : Low h B 1 :=
  (Real.rpow_one _).le

lemma high_rpow (h : PowBase B s) (a : ℝ) : High h (B ^ a) a :=
  le_of_eq <| abs_of_pos (h.rpow_pos _)

lemma low_rpow (h : PowBase B s) (a : ℝ) : Low h (B ^ a) a :=
  le_refl _

lemma high_one (h : PowBase B s) : High h (1 : ℝ) 0 :=
  le_of_eq <| (abs_one).trans (Real.rpow_zero _).symm

lemma low_one (h : PowBase B s) : Low h (1 : ℝ) 0 :=
  (Real.rpow_zero _).le

lemma high_nat (h : PowBase B s) (n k : ℕ) (hk : (n.ble (2 ^ k)) = true) :
    High h (n : ℝ) (s * k) := by
  have : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.le_of_ble_eq_true hk
  rw [High, Real.rpow_mul_natCast h.pos.le, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact this.trans <| pow_le_pow_left₀ zero_le_two h.two_le k

lemma low_nat (h : PowBase B s) (n : ℕ) (hn : (1 : ℕ).ble n = true) :
    Low h (n : ℝ) 0 :=
  (Real.rpow_zero _).le.trans (Nat.one_le_cast.mpr (Nat.le_of_ble_eq_true hn))

private lemma add_max (h : PowBase B s) (a b : ℝ) :
    B ^ a + B ^ b ≤ B ^ (max a b + s) := by
  rw [Real.rpow_add h.pos, mul_comm]
  refine le_trans ?_ <| mul_le_mul_of_nonneg_right h.two_le (h.rpow_pos _).le
  rw [two_mul]
  exact add_le_add
    (Real.rpow_le_rpow_of_exponent_le h.one_lt.le (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le h.one_lt.le (le_max_right _ _))

section
variable {E : Type*} [SeminormedAddCommGroup E] {x y : E}

lemma high_zero (h : PowBase B s) : High h (0 : E) 0 :=
  norm_zero.le.trans (h.rpow_pos _).le

lemma high_add (hx : High h x a) (hy : High h y b) :
    High h (x + y) (max a b + s) :=
  (norm_add_le ..).trans <| (add_le_add hx hy).trans (add_max h a b)

lemma high_neg (hx : High h x a) : High h (-x) a :=
  (norm_neg _).le.trans hx

lemma high_sub (hx : High h x a) (hy : High h y b) :
    High h (x - y) (max a b + s) := by
  rw [sub_eq_add_neg]
  exact high_add hx (high_neg hy)

lemma high_norm (hx : High h x a) : High h ‖x‖ a :=
  (norm_norm _).le.trans hx

lemma high_dist (hx : High h (x - y) a) : High h (dist x y) a := by
  rw [dist_eq_norm]
  exact high_norm hx

end

lemma high_abs (hx : High h x a) : High h |x| a := high_norm hx

lemma high_mul (hx : High h x a) (hy : High h y b) : High h (x * y) (a + b) := by
  rw [High, norm_mul, Real.rpow_add h.pos]
  exact mul_le_mul hx hy (norm_nonneg _) (h.rpow_pos _).le

lemma low_mul (hx : Low h x a) (hy : Low h y b) : Low h (x * y) (a + b) := by
  rw [Low, Real.rpow_add h.pos]
  exact mul_le_mul hx hy (h.rpow_pos _).le hx.pos.le

lemma high_inv (hx : Low h x a) : High h x⁻¹ (-a) := by
  rw [High, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.pos), Real.rpow_neg h.pos.le]
  exact inv_anti₀ (h.rpow_pos _) hx

lemma low_inv (hx : High h x a) (pos : 0 < x) : Low h x⁻¹ (-a) := by
  rw [Low, Real.rpow_neg h.pos.le]
  exact inv_anti₀ pos hx.le

lemma high_div (hx : High h x a) (hy : Low h y b) : High h (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact high_mul hx (high_inv hy)

lemma low_div (hx : Low h x a) (hy : High h y b) (pos : 0 < y) :
    Low h (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact low_mul hx (low_inv hy pos)

lemma high_pow {n : ℕ} (hx : High h x a) : High h (x ^ n) (a * n) := by
  rw [High, Real.rpow_mul_natCast h.pos.le, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx n

lemma low_pow {n : ℕ} (hx : Low h x a) : Low h (x ^ n) (a * n) := by
  rw [Low, Real.rpow_mul_natCast h.pos.le]
  exact pow_le_pow_left₀ (h.rpow_pos _).le hx n

private lemma sqrt_rpow (h : PowBase B s) (a : ℝ) :
    √(B ^ a) = B ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h.pos.le, mul_one_div]

lemma high_sqrt (hx : High h x a) : High h (√x) (a / 2) := by
  rw [High, ← sqrt_rpow h, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hx.le

lemma low_sqrt (hx : Low h x a) : Low h (√x) (a / 2) := by
  rw [Low, ← sqrt_rpow h]
  exact Real.sqrt_le_sqrt hx

lemma high_max (hx : High h x a) (hy : High h y b) :
    High h (max x y) (max a b) := by
  rcases max_choice x y with e | e
  · rw [e]
    exact le_trans hx (Real.rpow_le_rpow_of_exponent_le h.one_lt.le <| le_max_left ..)
  · rw [e]
    exact le_trans hy (Real.rpow_le_rpow_of_exponent_le h.one_lt.le <| le_max_right ..)

lemma low_min (hx : Low h x a) (hy : Low h y b) :
    Low h (min x y) (min a b) :=
  le_min ((Real.rpow_le_rpow_of_exponent_le h.one_lt.le (min_le_left ..)).trans hx)
    ((Real.rpow_le_rpow_of_exponent_le h.one_lt.le (min_le_right ..)).trans hy)

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

lemma high_prod {x : E} {y : F} (hx : High h x a) (hy : High h y b) :
    High h (x, y) (max a b) :=
  max_le (le_trans hx <| Real.rpow_le_rpow_of_exponent_le h.one_lt.le (le_max_left ..))
    (le_trans hy <| Real.rpow_le_rpow_of_exponent_le h.one_lt.le (le_max_right ..))

lemma high_fst {x : E × F} (hx : High h x a) : High h x.1 a :=
  (le_max_left ..).trans hx

lemma high_snd {x : E × F} (hx : High h x a) : High h x.2 a :=
  (le_max_right ..).trans hx

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma high_smul {y : E} (hx : High h x a) (hy : High h y b) :
    High h (x • y) (a + b) := by
  rw [High, Real.rpow_add h.pos, norm_smul]
  exact mul_le_mul hx hy (norm_nonneg _) (h.rpow_pos _).le

lemma high_clm_apply {x : E →L[ℝ] F} {y : E} (hx : High h x a) (hy : High h y b) :
    High h (x y) (a + b) := by
  rw [High, Real.rpow_add h.pos]
  exact (x.le_opNorm _).trans (mul_le_mul hx hy (norm_nonneg _) (h.rpow_pos _).le)

end PowerBound
end OAI.MathematicalPhysics.NewtonianGravity

end

public meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.PowerBound

open Lean Meta Elab Tactic

private structure Hint where
  high : Bool
  key : Expr
  proof : Expr

private structure Rule where
  decl : Name
  /-- Optionally specialize the first few explicit arguments. -/
  args : Array Expr := #[]
  /-- Do not use this hint further down the branch. -/
  used : Option Nat := none

private def rule (n : Name) : Rule := { decl := n }

private structure Ctx where
  base : Expr
  hb : Expr
  hints : Array Hint

private def powRule (high : Bool) (p : Expr) : MetaM Rule := do
  if ← isDefEq (← inferType p) (.const ``Nat []) then
    return rule (if high then ``high_pow else ``low_pow)
  return rule (if high then ``high_rpow else ``low_rpow)

private def litRule (c : Ctx) (high : Bool) (n : ℕ) : MetaM Rule := do
  if n == 0 then
    unless high do throwError "cannot infer positive lower bound for zero"
    return rule ``high_zero
  if n == 1 then return rule (if high then ``high_one else ``low_one)
  let h ← mkEqRefl (.const ``Bool.true [])
  if high then
    let k := (n - 1).log2 + 1
    return { decl := ``high_nat, args := #[c.hb, mkNatLit n, mkNatLit k, h] }
  return { decl := ``low_nat, args := #[c.hb, mkNatLit n, h] }

private def dispatch (high : Bool) : Name → Option Name
  | ``HMul.hMul => some (if high then ``high_mul else ``low_mul)
  | ``HDiv.hDiv => some (if high then ``high_div else ``low_div)
  | ``Inv.inv => some (if high then ``high_inv else ``low_inv)
  | ``Real.sqrt => some (if high then ``high_sqrt else ``low_sqrt)
  | ``HAdd.hAdd => if high then some ``high_add else none
  | ``HSub.hSub => if high then some ``high_sub else none
  | ``Neg.neg => if high then some ``high_neg else none
  | ``dist => if high then some ``high_dist else none
  | ``Max.max => if high then some ``high_max else none
  | ``Prod.mk => if high then some ``high_prod else none
  | ``Prod.fst => if high then some ``high_fst else none
  | ``Prod.snd => if high then some ``high_snd else none
  | ``HSMul.hSMul => if high then some ``high_smul else none
  | ``DFunLike.coe => if high then some ``high_clm_apply else none
  | ``Min.min => if high then none else some ``low_min
  | _ => none

private def reveal (x : Expr) : MetaM Expr := do
  withReducible <| whnfHeadPred x fun y => do
    match y.getAppFn.constName?.getD .anonymous with
    | ``OfNat.ofNat | ``HPow.hPow | ``Norm.norm | ``abs => return false
    | n => return (dispatch true n).isNone && (dispatch false n).isNone

private def matchHint (c : Ctx) (high : Bool) (x : Expr) (decl : Name) :
    MetaM (Option Rule) := do
  for hi : i in [:c.hints.size] do
    let h := c.hints[i]
    unless high == h.high do continue
    if ← withReducibleAndInstances <| isDefEq x h.key then
      return some ⟨decl, #[h.proof], some i⟩
  return none

private def pick (c : Ctx) (ty : Expr) : MetaM Rule := do
  let high := ty.isAppOf ``High
  let x ← reveal ty.appFn!.appArg!
  if ← withReducibleAndInstances <| isDefEq x c.base then
    return rule (if high then ``high_base else ``low_base)
  if high then
    let norm := mkAppN (.const ``Norm.norm ty.getAppFn.constLevels!)
      (ty.getAppArgs.extract 3 6)
    if let some r ← matchHint c true norm ``upper then return r
    if x.isAppOf ``Norm.norm then return rule ``high_norm
    if x.isAppOf ``abs then return rule ``high_abs
  if let some r ← matchHint c high x (if high then ``signed else ``lower) then return r
  if let some n := x.nat? then return ← litRule c high n
  let head := x.getAppFn.constName?.getD .anonymous
  if head == ``HPow.hPow && x.isApp then return ← powRule high x.appArg!
  if let some r := dispatch high head then return rule r
  if high then throwError "cannot bound norm of{indentExpr x}"
  throwError "cannot infer positive lower bound of{indentExpr x}"

private def instantiateRule (r : Rule) (ty : Expr) : MetaM (Expr × Array Expr) := do
  let f ← mkConstWithFreshMVarLevels r.decl
  let (args, bis, tgt) ← forallMetaTelescope (← inferType f)
  let unify : Expr → Expr → MetaM Unit := fun x y => do
    unless ← isDefEq x y do
      throwError "using {r.decl}, mismatch:{indentExpr x}with:{indentExpr y}"
  -- With a hint `|x| ≤ y`, match on the goal first to know what norm instance to use.
  if r.used.isSome then unify tgt ty
  let mut i := 0
  for arg in args, bi in bis do
    if hi : i < r.args.size then
      if bi.isExplicit then
        let x := r.args[i]
        unify (← inferType arg) (← inferType x)
        unify arg x
        i := i + 1
  if r.used.isNone then unify tgt ty
  for arg in args, bi in bis do
    if bi == .instImplicit && !(← arg.mvarId!.isAssigned) then
      unify arg (← synthInstance (← instantiateMVars (← inferType arg)))
  return (mkAppN f args, args)

private abbrev M := StateRefT (Array MVarId) MetaM

/-- Backward application. High/low subgoals recursively solved (instantiating
their metavariable exponents along the way); arithmetic subgoals left to user. -/
private partial def solve (c : Ctx) (goal : MVarId) (ty : Expr) (r : Rule) : M Unit :=
  withIncRecDepth do
  let (pf, args) ← instantiateRule r ty
  goal.assign pf
  let c := if let some i := r.used then { c with hints := c.hints.eraseIdx! i } else c
  for arg in args do
    let g := arg.mvarId!
    unless ← g.isAssigned do
      let ty ← instantiateMVars (← g.getType)
      if ty.isAppOf ``High || ty.isAppOf ``Low then
        solve c g ty (← pick c ty)
  for arg in args do
    let g := arg.mvarId!
    unless ← g.isAssigned do
      let ty ← instantiateMVars (← g.getType)
      if ty.hasExprMVar || !(ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt) then
        throwError "unexpected subgoal using {r.decl}:{indentExpr ty}"
      g.setKind .syntheticOpaque
      modify (·.push g)

private def fact (stx : Term) : TacticM (Expr × Expr) := do
  let p ← instantiateMVars (← elabTermEnsuringType stx none)
  let ty ← instantiateMVars (← inferType p)
  if p.hasExprMVar || ty.hasExprMVar then
    throwErrorAt stx "expected term with no metavariables"
  return (p, ty.consumeMData)

private def hint (high : Bool) (stx : Term) : TacticM Hint := do
  let (p, ty) ← fact stx
  let_expr LE.le _ _ x y := ty | throwErrorAt stx "expected ≤"
  return ⟨high, if high then x else y, p⟩

/-- Bound each side by powers of a single base; reduce to comparing the exponents.

```lean
example (B x : ℝ) (hb : OAI.MathematicalPhysics.NewtonianGravity.PowBase B 1) (hx : |x| ≤ B^2) :
    3 * |1 - x| ≤ B^5 := by
  power_bound hb [hx]
  norm_num
```

Syntax: `power_bound base [upper_hints] [lower_hints]`. Hint lists optional.
`base : OAI.MathematicalPhysics.NewtonianGravity.PowBase B s` says `1 < B` and `2 ≤ B^s`.

Goal format: `x ≤ y` or `x < y` (real). The tactic infers bounds
`‖x‖ ≤ B ^ a` and `B ^ b ≤ y`, and leaves the exponent goal `a ≤ b` or
`a < b`, respectively. There may also be side goals on signs. Use on
straightforward estimates; no backtracking or guessing.

* Addition/subtraction (upper bounds): new exponent `max a b + s`.
  Similarly for vectors in normed spaces.
* Multiplication/division over ℝ: add/subtract exponents. When proving
  a lower bound on a quotient (or reciprocal), the denominator must be
  positive; this is left as a side goal.
* Natural number literals `n ≥ 1`: lower exponent 0; upper exponent
  `s * k` with `k = ⌈log₂ n⌉`. Upper exponent for 0 is taken as 0.
* Recognizes `B`, real powers of `B`, Nat powers of expressions, square
  roots, min (lower), max (upper), norms/distances, scalar multiplication
  and CLM application over ℝ, pairs/projections. Syntax directed (will
  try unfolding lets and reducible aliases).
* For an upper bound on `x`, give an upper hint `h : ‖x‖ ≤ y` (or
  `|x| ≤ y`); the tactic will continue by bounding `y`.
  Alternatively, for a real x give `h : x ≤ y` and the tactic will leave
  a side goal `0 ≤ x`.
* For a lower bound on `x`, give a lower hint `h : y ≤ x` and the tactic
  will continue in the same way.
* Hints matched by definitional equality (reducible + instances).
  Priority: match base, norm hint (first match), strip outer norm or
  absolute value, other hint (first match), then other syntax rules.
  Each hint used at most once per branch of the recursive descent.
  Avoid hints that lead to a large expansion.

For ordinary goal state (unassigned main goal after elaborating the
arguments), fully determined types/hints, standard instances/operations.
-/
syntax (name := powerBound) &"power_bound" ppSpace term:max
  (ppSpace "[" term,* "]")? (ppSpace "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| power_bound $hb $[[$ups,*]]? $[[$los,*]]?) =>
    withMainContext do
      let goal ← getMainGoal
      let ty := (← instantiateMVars (← goal.getType)).consumeMData
      let decl ←
        if ty.isAppOf ``LE.le then pure ``finish_le
        else if ty.isAppOf ``LT.lt then pure ``finish_lt
        else throwError "expected ≤ or <"
      if ty.hasExprMVar then throwError "goal contains metavariables"
      let (h, th) ← fact hb
      let_expr PowBase base _ := th | throwErrorAt hb "expected proof of PowBase"
      let highs ← ups.mapM fun u => u.getElems.mapM (hint true)
      let lows ← los.mapM fun u => u.getElems.mapM (hint false)
      let hints := highs.getD #[] ++ lows.getD #[]
      unless (← getMainGoal) == goal do throwError "unexpected change to main goal"
      let (_, goals) ← (solve ⟨base, h, hints⟩ goal ty { decl, args := #[h] }).run #[]
      replaceMainGoal goals.toList

end OAI.MathematicalPhysics.NewtonianGravity.PowerBound
