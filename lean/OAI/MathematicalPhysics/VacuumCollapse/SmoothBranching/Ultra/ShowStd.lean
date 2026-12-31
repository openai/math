module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant

/-!
# Standardness with parameters

A hybrid of `ustd` and the standardness part of `upar`. Useful for assembling
expressions in named parameters (many of which may be `giant`s)
and some additional inputs of known standardness, even dependent
expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ShowStd

set_option autoImplicit false

@[expose] public section

/-- Standard tape, with many parameters available. In the tactic we
use that `tape k j` beta-delta-reduces to `giant j` if the guards
are definitionally true. -/
noncomputable def tape (k : ℕ) : Hy (ℕ → ℕ) :=
  fun j => if 0 < j ∧ j ≤ k then giant j else 0

lemma tape_std (k : ℕ) : Std k (tape k) := by
  induction k with
  | zero =>
    refine (Std.const (fun _ : ℕ => 0)).congr (.of_forall ?_)
    intro i
    funext j
    rw [tape, ite_eq_right (by omega)]
  | succ k ih =>
    refine ((ih.mono (Nat.le_succ k)).map₂ (std_giant (Nat.zero_lt_succ k))
      (fun t g j => if j = k + 1 then g else t j)).congr (.of_forall ?_)
    intro i
    funext j
    dsimp only [tape]
    by_cases hj : j = k + 1
    · subst j
      simp
    simp only [ite_eq_right hj, show (0 < j ∧ j ≤ k+1) ↔ (0 < j ∧ j ≤ k) by omega]

end

meta section

open Lean Meta

/-- Expose parameter dependence but deliberately do not attempt to
unfold through arbitrary operations. -/
private def expand (i e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    unless e.containsFVar i.fvarId! do return .done e
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let some n := e.getAppFn.constName? then
      if uparDefAttr.hasTag (← getEnv) n then
        if let some e' ← unfoldDefinition? e true then
          return .visit e'
    return .continue)

private def parts (t : Expr) : MetaM (Expr × Expr × Expr) := do
  let t := (← instantiateMVars t).headBeta.consumeMData
  if t.hasExprMVar then throwError "show_std: metavariables"
  unless t.isAppOfArity ``Std 3 do throwError "show_std: expected Std"
  return (t.getArg! 0, t.getArg! 1, t.getArg! 2)

/-- Abstract hints in order (as for `ustd`), then replace remaining
giant readings off a single tape. Validate the term after abstraction;
it needn't always be type-correct in dependent situations. -/
private def abstractInputs (x : Expr) (hs : Array Expr) : MetaM Expr :=
  withLocalDeclD `i (mkConst ``UIdx) fun i => do
    let mut e ← expand i (.app x i)
    for h in hs do
      let (α, _, y) ← parts (← inferType h)
      let y ← expand i (.app y i)
      let body ← withImplicit <| kabstract e y
      let f := Expr.lam `v α body .default
      Meta.check f
      e := f
    let e' := e
    let n := mkConst ``Nat
    withLocalDeclD `tape (← mkArrow n n) fun v => do
      let body ← Core.transform e' (post := fun e =>
        if e.isAppOfArity ``giant 2 && e.appArg!.consumeMData == i then
          return .done (mkApp v (e.getArg! 0))
        else
          return .done e)
      if body.containsFVar i.fvarId! then
        throwError "show_std: expression still depends on index: {body}"
      let f ← mkLambdaFVars #[v] body
      Meta.check f
      return f

/-- Prove a `Std k` goal from supplied hints of that same level.
Like `ustd`, but supports parameter expressions (see `show_std`). -/
public def prove (goal : Expr) (hs : Array Expr) : MetaM Expr := do
  let (_, k, x) ← parts goal
  let f ← abstractInputs x hs
  let mut pf ← mkAppM ``Std.map #[mkApp (mkConst ``tape_std) k, f]
  for h in hs.reverse do pf ← mkAppM ``Std.app #[pf, h]
  unless ← isDefEq (← inferType pf) goal do
    throwError "show_std: abstraction mismatch (giant level outside 1..goal level?)"
  return pf

open Elab Tactic

/-- As `ustd [hx,...]` (standardness at a fixed level of an expression
formed pointwise from inputs with proofs `hx,...` of standardness),
but also allows `giant j` parameters for levels computing essentially as
numerals `1 ≤ j ≤ target level`; unfolds definitions marked `upar_def`.

For example, given `hs : Std 9000 s`, `show_std [hs]` could prove
`Std 9000 (s + giant 1100)`. -/
scoped syntax &"show_std" " [" term,* "]" : tactic

elab_rules : tactic
| `(tactic| show_std [$hs,*]) => closeMainGoalUsing `show_std fun t _ => do
  let (_, k, _) ← parts t
  let hs ← hs.getElems.mapM fun h => do
    let u ← mkFreshLevelMVar
    let α ← mkFreshExprMVar (mkSort (.succ u))
    let y ← mkFreshExprMVar (mkApp (.const ``Hy [.succ u]) α)
    elabTermEnsuringType h <| mkApp3 (.const ``Std [u]) α k y
  prove (← instantiateMVars t) (← hs.mapM instantiateMVars)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ShowStd
