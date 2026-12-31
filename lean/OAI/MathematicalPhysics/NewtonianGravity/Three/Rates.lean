module

public import OAI.MathematicalPhysics.NewtonianGravity.Est
public import OAI.MathematicalPhysics.NewtonianGravity.Setting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
meta import Mathlib.Util.ElabWithoutMVars

/-!
# Power-rate calculus and tactics

## The `cost` tactic

Many numerical estimates compare two powers of the large scale. The exponents involve
fixed knobs (`Knobs`) subject to the order of choices in §CL. Instead of proving a separate
`∀ᶠ k in hierarchy` statement for each inequality, we can assume *all* knobs are
well-separated (`Strong`). This lets us do pointwise arithmetic using local hypotheses as
well (`cost`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cost

open Knobs

public theorem lit_lt (i j : Nat) (h : i.succ.ble j = true) : i < j :=
  Nat.ble_eq.mp h

meta section

open Lean Meta

/-- Options for `cost`. -/
public structure Config extends Est.Config where
  zeta := true
  /-- Add gaps for all literal pairs, rather than adjacent ranks only. -/
  pairs : Bool := false

/-! ### Expose knobs in real arithmetic syntax -/

/-- Use of a rank in an `est` expression. -/
private structure Cell where
  k : Expr
  i : Expr
  high : Bool := false
  low : Bool := false
  ordinal : Bool := false
deriving Inhabited

private structure State where
  cells : Array Cell := #[]
  cache : Std.HashMap Expr Expr := {}

private abbrev M := StateT State MetaM

private def record (k i : Expr) (f : Cell → Cell) : M Unit :=
  modify fun s =>
    let cells :=
      if let some idx := s.cells.findIdx? fun c => c.k == k && c.i == i then
        s.cells.modify idx f
      else s.cells.push (f { k, i })
    { s with cells }

-- Preserve arithmetic syntax but try unfolding reducible aliases.
private inductive Op where
  | stop
  | unary
  | binary
  | hi
  | lo
  | natCast
  | ratCast

private def ops : Std.HashMap Name Op := .ofList <|
  [(``Knobs.hi, .hi), (``Knobs.lo, .lo), (``Nat.cast, .natCast), (``Rat.cast, .ratCast)] ++
  ([``Not, ``Neg.neg, ``Inv.inv, ``abs, ``Norm.norm, ``Real.sqrt].map (·, .unary)) ++
  ([``And, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne,
    ``HAdd.hAdd, ``Add.add, ``HSub.hSub, ``Sub.sub, ``HMul.hMul, ``Mul.mul,
    ``HDiv.hDiv, ``Div.div, ``HSMul.hSMul, ``HPow.hPow, ``Max.max, ``Min.min].map (·, .binary)) ++
  ([``False, ``OfNat.ofNat, ``OfScientific.ofScientific, ``Zero.zero, ``One.one,
    ``Int.cast, ``Inner.inner, ``Dist.dist, ``NNReal.toReal,
    ``Knobs.hiq, ``Knobs.loq, ``Knobs.ord].map (·, .stop))

private def op? (e : Expr) : Option Op := do
  ops[(← e.getAppFn.constName?)]?

private def head (e : Expr) : MetaM Expr :=
  if (op? e).isSome then pure e else
  withReducible <| whnfHeadPred e fun a => return (op? a).isNone

private def atom (high : Bool) (k i : Expr) : M Expr := do
  let i ← head i
  record k i fun c => if high then { c with high := true } else { c with low := true }
  return mkApp2 (mkConst <| if high then ``Knobs.hi else ``Knobs.lo) k i

private partial def norm (expr : Expr) : M Expr := do
  if let some r := (← get).cache[expr]? then return r
  let e ← head expr
  let r ← step e
  modify fun s => { s with cache := s.cache.insert expr r }
  return r
where
  step (e : Expr) : M Expr := do
    match (op? e).getD .stop with
    | .stop => return e
    | .unary =>
        let .app f x := e | return e
        return e.updateApp! f (← norm x)
    | .binary =>
        let .app g y := e | return e
        let .app f x := g | return e
        return e.updateApp! (g.updateApp! f (← norm x)) (← norm y)
    | .hi =>
        let_expr Knobs.hi k i := e | return e
        atom true k i
    | .lo =>
        let_expr Knobs.lo k i := e | return e
        atom false k i
    | .natCast =>
        let_expr Nat.cast _ _ x := e | return e
        let x ← head x
        let_expr Knobs.ord k i := x | return e.updateApp! e.appFn! x
        let i ← head i
        record k i fun c => { c with ordinal := true, high := true }
        return e.updateApp! e.appFn! (x.updateApp! x.appFn! i)
    | .ratCast =>
        let_expr Rat.cast α _ x := e | return e
        let x ← head x
        let e := e.updateApp! e.appFn! x
        unless ← withReducibleAndInstances (isDefEq α (mkConst ``Real)) do return e
        let change (high : Bool) (k i : Expr) : M Expr := do
          let a := mkApp2 (mkConst <| if high then ``Knobs.hi else ``Knobs.lo) k i
          if ← withTransparency .default (isDefEq e a) then atom high k i else return e
        match_expr x with
        | Knobs.hiq k i => change true k i
        | Knobs.loq k i => change false k i
        | _ => return e

/-! ### Facts -/

private def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

private def factsFor (cfg : Config) (k inst : Expr) (cells : Array Cell) (tr : Expr) :
    Array Expr := Id.run do
  let mut facts := #[]
  for c in cells do
    if c.high then facts := facts.push (app ``Strong.large #[k, inst, c.i])
    if c.low then
      facts := facts.push (app ``Knobs.lo_pos #[k, c.i])
      facts := facts.push (app ``Strong.small #[k, inst, c.i])
    if c.ordinal then facts := facts.push (app ``cost_ord_bounds #[k, c.i])
    if c.low && c.high then facts := facts.push (app ``cost_pair_eq #[k, c.i])

  let lits := cells.filterMap fun c => (c.i.rawNatLit? <|> c.i.nat?).map (·, c)
  let lits := lits.qsort fun a b => a.1 < b.1
  for (test, lem) in [(Cell.high, ``Strong.gap_hi), (Cell.low, ``Strong.gap_lo)] do
    for i in [:lits.size] do
      let (a, c) := lits[i]!
      if test c then
        for j in [i+1:lits.size] do
          let (b, d) := lits[j]!
          if a < b && test d then
            let h := app ``lit_lt #[c.i, d.i, tr]
            facts := facts.push (app lem #[k, inst, c.i, d.i, h])
            unless cfg.pairs do break
  return facts

private def facts (cfg : Config) (cells : Array Cell) : MetaM (Array Expr) := do
  if cells.size > 100 then throwError "cost: too many knobs"
  let mut proofs := #[]
  let tr ← mkEqRefl (mkConst ``Bool.true)
  for k in (cells.toList.map Cell.k).eraseDups do
    let inst ← synthInstance (app ``Strong #[k])
    proofs := proofs ++ factsFor cfg k inst (cells.filter fun c => c.k == k) tr
  return proofs

/-! ### Driver -/

/-- Like `cost [hs]` on a goal with given type. -/
public def prove (cfg : Config) (type : Expr) (hs : Array Expr) : MetaM Expr :=
  withNewMCtxDepth do
    let ((goal, args), s) ← withConfig (fun c => { c with zetaDelta := cfg.zeta }) <|
      StateT.run (s := {}) do
        let goal ← norm (← instantiateMVars type)
        let args ← hs.mapM fun h => do
          let h ← instantiateMVars h
          let t ← instantiateMVars (← inferType h)
          let t' ← norm t
          return if t == t' then h else mkExpectedPropHint h t'
        return (goal, args)
    Est.prove cfg.toConfig goal (args ++ (← facts cfg s.cells))

open Lean.Elab Tactic

declare_config_elab elabConfig Config

public section

open Lean.Parser.Tactic

/--
Like `est`, adding facts about knobs from `[k.Strong]`.

* First tries unfolding reducible abbreviations and lets at the head of arithmetic
  expressions (use `-zeta` for fewer lets).
* Recognizes `k.hi i`, `k.lo i`, and direct real casts of `k.hiq i`, `k.loq i`, `k.ord i`.
* For ranks used, adds:
  * Absolute bounds hi > 10^12, 0 < lo < 10^-12, and hi ≤ ord < hi + 1.
  * Gaps hi j > 10^12 * hi i if i < j are consecutive among literal ranks using
    `hi` or `ord`. Similarly for lo in reverse. `+pairs` uses all pairs instead.
  * hi * lo = 1 if both used at the same rank (ord counts as also using hi).
* Use syntactically identical `k` and ranks. See also `est` (including precautions).

```
example (k : Knobs) [k.Strong] (x : ℝ) (h : x ≤ k.tiny) :
    max (2 * x) k.b + k.b < k.A / 100 := by
  cost [h]
```
-/
syntax (name := costTac) &"cost" optConfig (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cost $cfg:optConfig $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let cfg ← elabConfig cfg
    let args ← ((hs.map (·.getElems)).getD #[]).mapM (elabTermWithoutNewMVars `cost)
    unless (← getMainGoal) == g do throwError "goal changed"
    closeMainGoalUsing `cost fun type _ => prove cfg type args

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.Cost

/-! ## Accounting for rates

The weights in our estimates are usually powers of the large scale.
The `rates` tactic compares such weights using `cost` on their exponents.
It handles both rounded and exact powers. The goals can be e.g. big O,
little o, tendsto zero/infinity, eventual positivity, or eventual inequalities
with slack.

For more general arithmetic on estimates, see also the `growth` tactic.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
open Filter Topology Asymptotics

/-- A weight `f` at power `x` of a large scale `L`. -/
structure Weight {ι : Type} (l : Filter ι) (L f : ι → ℝ) (x : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < f i
  theta : f =Θ[l] (fun i => L i ^ x)

variable {ι : Type} {l : Filter ι} {L f g : ι → ℝ} {x y : ℝ}

theorem Weight.comp {κ : Type} {v : Filter κ} {p : κ → ι} (hf : Weight l L f x)
    (hp : Tendsto p v l) : Weight v (L ∘ p) (f ∘ p) x :=
  ⟨hp.eventually hf.pos, hf.theta.1.comp_tendsto hp, hf.theta.2.comp_tendsto hp⟩

theorem Weight.congr (hf : Weight l L f x) (e : f =ᶠ[l] g) : Weight l L g x :=
  ⟨(hf.pos.and e).mono fun _ ⟨h, he⟩ => he ▸ h, e.symm.trans_isTheta hf.theta⟩

variable (hL : Tendsto L l atTop)

private theorem scale_pos (hL : Tendsto L l atTop) : ∀ᶠ i in l, 0 < L i :=
  hL.eventually (eventually_gt_atTop _)

theorem Weight.nonneg (hf : Weight l L f x) : ∀ᶠ i in l, 0 ≤ f i :=
  hf.pos.mono fun _ h => h.le

theorem Weight.abs (hf : Weight l L f x) : Weight l L (fun i => |f i|) x :=
  hf.congr <| hf.nonneg.mono fun _ h => (abs_of_nonneg h).symm

theorem weight_const (l : Filter ι) (L : ι → ℝ) (c : ℝ) (hc : 0 < c) :
    Weight l L (fun _ => c) 0 :=
  ⟨.of_forall fun _ => hc, (isTheta_const_const hc.ne' one_ne_zero).trans_eventuallyEq
    (.of_forall fun _ => (Real.rpow_zero _).symm)⟩

theorem weight_one (l : Filter ι) (L : ι → ℝ) : Weight l L (fun _ => 1) 0 :=
  weight_const l L 1 zero_lt_one

theorem Weight.adjust (hf : Weight l L f x) (y : ℝ) (e : x = y) : Weight l L f y :=
  e ▸ hf

private theorem dominated (hf : ∀ᶠ i in l, 0 ≤ f i) (h : ∀ᶠ i in l, f i ≤ g i) :
    f =O[l] g :=
  .of_bound' <| (hf.and h).mono fun _ ⟨a, b⟩ =>
    (Real.norm_of_nonneg a).le.trans (b.trans (le_abs_self _))

theorem weight_grain (l : Filter ι) (n : ι → ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Weight l (fun i => (2 : ℝ) ^ n i) (fun i => grain r (n i)) (-r) := by
  have h : ∀ᶠ i in l, 0 < grain r (n i) := .of_forall fun _ => grain_pos _ _
  refine ⟨h, dominated (h.mono fun _ h => h.le) (.of_forall fun _ => grain_le ..), ?_⟩
  refine .of_bound 2 (.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (pow_nonneg zero_le_two _) _),
    Real.norm_of_nonneg (grain_pos ..).le, ← div_le_iff₀' zero_lt_two]
  exact le_grain hr _

include hL

theorem weight_scale : Weight l L L 1 :=
  ⟨scale_pos hL, (isTheta_refl L l).trans_eventuallyEq
    (.of_forall fun _ => (Real.rpow_one _).symm)⟩

theorem weight_rpow (x : ℝ) : Weight l L (fun i => L i ^ x) x :=
  ⟨(scale_pos hL).mono fun _ h => Real.rpow_pos_of_pos h _, isTheta_refl ..⟩

namespace Weight

variable (hf : Weight l L f x) (hg : Weight l L g y)
include hf

theorem inv : Weight l L (fun i => (f i)⁻¹) (-x) :=
  ⟨hf.pos.mono fun _ h => inv_pos_of_pos h, hf.theta.inv.trans_eventuallyEq
    ((scale_pos hL).mono fun _ h => (Real.rpow_neg h.le _).symm)⟩

theorem rpow (b : ℝ) : Weight l L (fun i => f i ^ b) (x * b) :=
  ⟨hf.pos.mono fun _ h => Real.rpow_pos_of_pos h _,
    (hf.theta.rpow hf.nonneg (weight_rpow hL _).nonneg).trans_eventuallyEq
    ((scale_pos hL).mono fun _ h => (Real.rpow_mul h.le ..).symm)⟩

theorem pow (b : ℕ) : Weight l L (fun i => f i ^ b) (x * b) :=
  (hf.rpow hL _).congr (.of_forall fun _ => Real.rpow_natCast ..)

theorem zpow (b : ℤ) : Weight l L (fun i => f i ^ b) (x * b) :=
  (hf.rpow hL _).congr (.of_forall fun _ => Real.rpow_intCast ..)

theorem sqrt : Weight l L (fun i => Real.sqrt (f i)) (x * (1 / 2)) :=
  (hf.rpow hL _).congr (.of_forall fun _ => (Real.sqrt_eq_rpow ..).symm)

include hg

theorem mul : Weight l L (fun i => f i * g i) (x + y) :=
  ⟨(hf.pos.and hg.pos).mono fun _ h => mul_pos h.1 h.2,
    (hf.theta.mul hg.theta).trans_eventuallyEq
    ((scale_pos hL).mono fun _ h => (Real.rpow_add h ..).symm)⟩

theorem div : Weight l L (fun i => f i / g i) (x + -y) :=
  (hf.mul hL (hg.inv hL)).congr (.of_forall fun _ => (div_eq_mul_inv ..).symm)

theorem isLittleO (h : x < y) : f =o[l] g :=
  hf.theta.trans_isLittleO <| (IsLittleO.of_tendsto_div_atTop
    (((tendsto_rpow_atTop (sub_pos.mpr h)).comp hL).congr'
      ((scale_pos hL).mono fun _ h => Real.rpow_sub h ..))).trans_isTheta hg.theta.symm

omit hL in
theorem isTheta (h : x = y) : f =Θ[l] g :=
  (hf.adjust _ h).theta.trans hg.theta.symm

theorem isBigO (h : x ≤ y) : f =O[l] g :=
  h.eq_or_lt.elim (fun h => (hf.isTheta hg h).1) (fun h => (hf.isLittleO hL hg h).isBigO)

theorem eventually_lt (h : x < y) : ∀ᶠ i in l, f i < g i :=
  let w := (hf.isLittleO hL hg h).eventuallyLT_norm_of_eventually_pos
    (hg.pos.mono fun _ h => norm_pos_iff.mpr h.ne')
  (hg.nonneg.and w).mono fun _ p =>
    lt_of_le_of_lt (le_abs_self _) (p.2.trans_le (Real.norm_of_nonneg p.1).le)

theorem eventually_le (h : x < y) : ∀ᶠ i in l, f i ≤ g i :=
  (hf.eventually_lt hL hg h).mono fun _ h => h.le

theorem add : Weight l L (fun i => f i + g i) (max x y) := by
  let m := weight_rpow hL (max x y)
  refine ⟨(hf.pos.and hg.pos).mono (fun _ p => add_pos p.1 p.2),
    (hf.isBigO hL m (le_max_left ..)).add (hg.isBigO hL m (le_max_right ..)), ?_⟩
  rcases le_total y x with h | h
  · rw [max_eq_left h]
    exact hf.theta.2.trans (dominated hf.nonneg
      (hg.nonneg.mono fun _ h => le_add_of_nonneg_right h))
  · rw [max_eq_right h]
    exact hg.theta.2.trans (dominated hg.nonneg
      (hf.nonneg.mono fun _ h => le_add_of_nonneg_left h))

theorem max' : Weight l L (fun i => max (f i) (g i)) (max x y) := by
  refine ⟨hf.pos.mono (fun _ h => h.trans_le (le_max_left ..)), ?_⟩
  refine IsTheta.trans ?_ (hf.add hL hg).theta
  exact ⟨dominated (hf.nonneg.mono fun _ h => h.trans (le_max_left ..))
      ((hf.nonneg.and hg.nonneg).mono fun _ p => max_le
        (le_add_of_nonneg_right p.2) (le_add_of_nonneg_left p.1)),
    (dominated hf.nonneg (.of_forall fun _ => le_max_left ..)).add
      (dominated hg.nonneg (.of_forall fun _ => le_max_right ..))⟩

theorem min' : Weight l L (fun i => min (f i) (g i)) (min x y) := by
  refine (((hf.inv hL).max' hL (hg.inv hL)).inv hL).adjust _
    (by rw [neg_sup, neg_neg, neg_neg]) |>.congr ?_
  filter_upwards [hf.pos, hg.pos] with i hf hg
  rcases le_total (f i) (g i) with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ hf h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hg h), inv_inv]

omit hg

theorem tendsZero (h : x < 0) : Tendsto f l (𝓝 0) :=
  (hf.isLittleO hL (weight_const _ _ _ zero_lt_one) h).tendsto_zero_of_tendsto tendsto_const_nhds

theorem tendsTop (h : 0 < x) : Tendsto f l atTop :=
  ((isLittleO_one_left_iff ℝ).mp ((weight_const _ _ _ zero_lt_one).isLittleO hL hf h)).congr'
    (hf.nonneg.mono fun _ h => Real.norm_of_nonneg h)

end Weight
end OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
end

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
meta section

open Lean Meta

private inductive Op
  | binary (lemmaName : Name)
  | power | grain | abs | inv | sqrt | atom
  deriving BEq

private def table : Std.HashMap Name (Nat × Op) := .ofList [
  (``grain, 2, .grain), (``Real.sqrt, 1, .sqrt),
  (``abs, 4, .abs), (``Norm.norm, 3, .abs), (``Inv.inv, 3, .inv),
  (``Max.max, 4, .binary ``Weight.max'), (``Min.min, 4, .binary ``Weight.min'),
  (``HPow.hPow, 6, .power), (``Pow.pow, 5, .power),
  (``HMul.hMul, 6, .binary ``Weight.mul), (``Mul.mul, 4, .binary ``Weight.mul),
  (``HSMul.hSMul, 6, .binary ``Weight.mul), (``SMul.smul, 5, .binary ``Weight.mul),
  (``HAdd.hAdd, 6, .binary ``Weight.add), (``Add.add, 4, .binary ``Weight.add),
  (``HDiv.hDiv, 6, .binary ``Weight.div), (``Div.div, 4, .binary ``Weight.div)]

private def op (e : Expr) : Op := Id.run do
  let some nm := e.getAppFn.constName? | return .atom
  let some (arity, op) := table[nm]? | return .atom
  return if e.getAppNumArgs == arity then op else .atom

private def head (i e : Expr) : MetaM Expr :=
  whnfHeadPred e fun e => return e.containsFVar i.fvarId! && op e == .atom

-- Heuristic matching of hints and of the large scale. Compare scalar
-- operands recursively to reduce the cost of failed defeq on reals.
private partial def sameHead (i e f : Expr) : MetaM Bool := do
  if e == f then return true
  if e.containsFVar i.fvarId! != f.containsFVar i.fvarId! then return false
  unless e.containsFVar i.fvarId! do return ← isDefEq e f
  let o := op e
  if o != op f then return false
  match o with
  | .atom => isDefEq e f
  | .inv | .sqrt | .abs => child e.appArg! f.appArg!
  | .power =>
    -- ʻ^ nᵢ’ on base scale, vs scalar raised to constant exponent
    unless e.appArg!.containsFVar i.fvarId! == f.appArg!.containsFVar i.fvarId! do
      return false
    child e.appFn!.appArg! f.appFn!.appArg! <&&> isDefEq e.appArg! f.appArg!
  | .grain =>
    isDefEq e.appFn!.appArg! f.appFn!.appArg! <&&> isDefEq e.appArg! f.appArg!
  | .binary _ =>
    child e.appFn!.appArg! f.appFn!.appArg! <&&> child e.appArg! f.appArg!
where
  child (e f : Expr) : MetaM Bool := do
    if e == f then return true
    sameHead i (← head i e) (← head i f)

private structure Ctx where
  i : Expr
  l : Expr
  L : Expr
  hL : Expr
  leaves : Array (Expr × Expr) := #[]
  facts : Array Expr := #[]

-- Apply lemma and prove final argument by cost.
private def viaCost (c : Ctx) (lem : Name) (args : Array Expr) : MetaM Expr := do
  let f ← mkAppM lem args
  let type ← inferType f
  unless type.isForall do throwError "rates: expected arrow"
  let proof ← try Cost.prove {} type.bindingDomain! c.facts catch ex =>
    throwError "rates: proving {type.bindingDomain!}\n{ex.toMessageData}"
  return mkApp f proof

private abbrev M := StateT (Std.HashMap Expr Expr) MetaM

private def dropIndex (c : Ctx) (e : Expr) : MetaM Expr := do
  unless e.containsFVar c.i.fvarId! do return e
  let e ← Core.betaReduce e
  if e.containsFVar c.i.fvarId! then throwError "rates: nonconstant exponent {e}"
  return e

-- Given scalar expression e(i), produce a Weight proof.
private partial def weigh (c : Ctx) (e : Expr) : M Expr := do
  let e ← head c.i e
  if let some r := (← get)[e]? then return r
  let r ← step e
  modify (·.insert e r)
  return r
where
  step (e : Expr) : M Expr := do
    for (f, h) in c.leaves do
      if ← sameHead c.i e f then return h
    -- Pointwise one can retain the index syntactically through its instance.
    if op e == .atom then
      let one ← mkNumeral (mkConst ``Real) 1
      if ← withDefault (isDefEq e one) then
        return ← mkAppM ``weight_one #[c.l, c.L]
    unless e.containsFVar c.i.fvarId! do
      return ← viaCost c ``weight_const #[c.l, c.L, e]
    match op e with
    | .atom => throwError "rates: unknown weight {e}"
    | .inv => mkAppM ``Weight.inv #[c.hL, ← weigh c e.appArg!]
    | .sqrt => mkAppM ``Weight.sqrt #[c.hL, ← weigh c e.appArg!]
    | .abs => mkAppM ``Weight.abs #[← weigh c e.appArg!]
    | .binary nm =>
      mkAppM nm #[c.hL, ← weigh c e.appFn!.appArg!, ← weigh c e.appArg!]
    | .grain =>
      let n ← mkLambdaFVars #[c.i] e.appArg!
      viaCost c ``weight_grain #[c.l, n, ← dropIndex c e.appFn!.appArg!]
    | .power =>
      let b ← dropIndex c e.appArg!
      let t ← inferType b
      let nm ← if ← isDefEq t (mkConst ``Real) then pure ``Weight.rpow
        else if ← isDefEq t (mkConst ``Nat) then pure ``Weight.pow else pure ``Weight.zpow
      mkAppM nm #[c.hL, ← weigh c e.appFn!.appArg!, b]

private def zero? (e : Expr) : MetaM Bool := do
  -- For notation 0 (or reduced Pi zero).
  let e ← withReducibleAndInstances <| whnfHeadPred e fun t =>
    return !(t.isAppOfArity ``Zero.zero 2 || t.isAppOfArity ``OfNat.ofNat 3 || op t != .atom)
  return e.isAppOfArity ``Zero.zero 2 ||
    (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.rawNatLit? == some 0)

private def inequality (c : Ctx) (pred : Expr) : M Expr := do
  let e ← whnfHeadPred (mkApp pred c.i) fun e =>
    return !(e.isAppOf ``LT.lt || e.isAppOf ``LE.le)
  let strict := e.isAppOf ``LT.lt
  unless strict || e.isAppOf ``LE.le do throwError "rates: expected inequality"
  let f := e.appFn!.appArg!
  if ← zero? f then
    let nm := if strict then ``Weight.pos else ``Weight.nonneg
    mkAppM nm #[← weigh c e.appArg!]
  else
    let nm := if strict then ``Weight.eventually_lt else ``Weight.eventually_le
    viaCost c nm #[c.hL, ← weigh c f, ← weigh c e.appArg!]

open Filter Asymptotics Topology

private def Ctx.checkIx (c : Ctx) (t : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType c.i) t.getAppArgs[0]! do
    throwError "rates: mismatch of index types"

private def heads : List Name :=
  [``IsBigO, ``IsLittleO, ``IsTheta, ``Tendsto, ``Filter.Eventually, ``Weight]

private def proveGoal (c : Ctx) (t : Expr) : M Expr := do
  let t ← whnfHeadPred t fun e => return !(heads.any e.isAppOf)
  let wt (f : Expr) := weigh c (mkApp f c.i)
  if heads.any t.isAppOf then c.checkIx t
  match_expr t with
  | IsBigO _ _ _ _ _ _ f g =>
    viaCost c ``Weight.isBigO #[c.hL, ← wt f, ← wt g]
  | IsLittleO _ _ _ _ _ _ f g =>
    viaCost c ``Weight.isLittleO #[c.hL, ← wt f, ← wt g]
  | IsTheta _ _ _ _ _ _ f g =>
    viaCost c ``Weight.isTheta #[← wt f, ← wt g]
  | Weight _ _ _ f x =>
    viaCost c ``Weight.adjust #[← wt f, x]
  | Tendsto _ _ f _ l' =>
    let nm := if l'.isAppOf ``atTop then ``Weight.tendsTop else ``Weight.tendsZero
    viaCost c nm #[c.hL, ← wt f]
  | Filter.Eventually _ p _ => inequality c p
  | _ => throwError "rates: unsupported goal"

private def Ctx.addHint (c : Ctx) (h : Expr) : MetaM Ctx := do
  let type ← instantiateMVars (← inferType h)
  unless ← isProof h do throwError "rates: hint not a proof"
  if let some t ← withReducible <| whnfUntil type ``Weight then
    c.checkIx t
    let f ← head c.i (mkApp t.appFn!.appArg! c.i)
    return { c with leaves := c.leaves.push (f, h) }
  return { c with facts := c.facts.push h }

private def solve (type hL : Expr) (args : Array Expr) : MetaM Expr :=
  withTransparency .default <| withNewMCtxDepth do
    let some t ← whnfUntil (← inferType hL) ``Tendsto | throwError "rates: expected Tendsto"
    let_expr Tendsto ι _ L l _ := t | throwError "rates: bad Tendsto"
    let proof ← withLocalDeclD `i ι fun i => do
      let mut c : Ctx := { i, l, L, hL }
      c ← c.addHint (← mkAppM ``weight_scale #[hL])
      c ← args.foldlM Ctx.addHint c
      let p ← instantiateMVars (← (proveGoal c type).run' {})
      if p.containsFVar i.fvarId! || p.hasExprMVar then throwError "rates: invalid proof"
      return p
    let t ← inferType proof
    unless ← isDefEq t type do throwError "rates: mismatch; got{indentExpr t}"
    return proof

open Lean.Elab Tactic

public section

/-- `rates hL [h₁, h₂, ...]` compares power weights of a large scale `L` using
`cost` on the exponents. `hL` proves `Tendsto L l atTop`.

* Goals on positive real weights: `=O`, `=o`, `=Θ`, `Tendsto` zero or `atTop`,
  `∀ᶠ` positive/nonneg, `∀ᶠ` inequality (with power slack), `Rates.Weight`.
* Weights: `L`, products, powers (constant exponents), quotients, inverses,
  max/min, sqrt, sums, positive constants. Also `grain r` for `r ≥ 0` (requires
  `L` the standard `2^n`). Uses head unfolding (even of non-abbrevs).
* Optional hints: real inequalities for `cost`, or proofs of `Rates.Weight l L f r`
  about extra atomic weights. Should display in the stated form.
* Goals/hints must have all parameters determined, use standard operations,
  weights filter-indexed on `Type`. Matching of scale/hints uses defeq heuristics.
  See also `cost` for restrictions.
-/
syntax &"rates" ppSpace term:max (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| rates $h $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let arg (h : Term) := do instantiateMVars (← elabTermWithoutNewMVars `rates h)
    let hL ← arg h
    let args ← ((hs.map (·.getElems)).getD #[]).mapM arg
    unless (← getMainGoal) == g do throwError "rates: goal changed"
    closeMainGoalUsing `rates fun t _ => do
      let t ← instantiateMVars t
      if t.hasExprMVar then throwError "rates: unresolved metavariable in goal"
      solve t hL args

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.Rates

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Rates Filter Asymptotics

variable {ι : Type} {l : Filter ι} {n : ι → ℕ} (k : Knobs) [k.Strong]
  (hL : Tendsto (fun i => (2 : ℝ) ^ (n i)) l atTop)

include hL

example : (fun i => k.chi (n i)) =o[l] (k.h ∘ n) := by rates hL

example (f : ι → ℝ) (hf : Weight l (fun i => (2 : ℝ) ^ (n i)) f (-2 * k.A))
    (C : ℝ) (hc : 0 < C) :
    (f * (k.chi ∘ n)) =O[l] (fun i => C * (k.h (n i)) ^ 3) := by
  rates hL [hf, hc]

example : ∀ᶠ i in l, max (k.h (n i)) (k.live (n i)) ≤ 1 := by rates hL

end OAI.MathematicalPhysics.NewtonianGravity.Three
