module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Persistence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Constructing signals

Tactic `zsignal`: fills in the signal when showing a condition
is flashing. (Used to transfer compact strict bounds on the optical
legacy even at late scales.)

* Goal `Flashes p P z ?s`. `?s` should be a metavariable from
  *outside*, i.e. its context doesn't include the zoom, port,
  observations `z`, etc.
* Supports `P` built from strict inequalities using ∧, ∨, →,
  negations of closed conditions (scalar inequalities/equalities
  or conjunctions thereof). Have `p.Scale` in context.
* Like `zread` (same hints and attribute for the reading rules),
  synthesizes the raw recipe. Abstracts world (`p.world`; will
  unfold `p.atWorld`) and raw observations (`z`, may be a tuple)
  from this recipe to fill in the signal.
* Also works on an individual reading subgoal (filling in a raw
  function of world and observations).
* Strictly syntactic on logic: write conditions with exactly
  `<`, `≤`, etc. For scientific notation there's `readsScientific`
  to use as a rule. See the example below for one usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

public section

open Lean Meta Elab Tactic Ultra ZoomCalc

theorem Flashes.not_eq [Request] [Design] [Block] {p : Port} {D : Type} {z : Hy D}
    [Zoom] {x y : K} {f : UIdx → D → ℝ}
    (hp : p.Scale) (hr : Reads |x-y| (f p.world z)) :
    Flashes p (¬ x = y) z (Signal.positive f) :=
  (pos hp hr).congr (abs_pos.trans sub_ne_zero)

open OfScientific in
theorem readsScientific [Zoom] (m : ℕ) (b : Bool) (e : ℕ) :
    Reads (ofScientific m b e : K) (ofScientific m b e) := by
  have h : K.real (ofScientific m b e) = ofScientific m b e := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]
    rfl
  rw [← h]
  exact Reads.real _

namespace ZSignal
meta section

/-- Normalize β-redexes and expand world references. -/
private def showWorld (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if e.isHeadBetaTarget then
      return .visit e.headBeta
    if e.isAppOf ``Port.atWorld then
      return .visit (← withDefault (unfoldDefinition e))
    return .done e)

private partial def subterms (e v : Expr) :
    Std.HashMap Expr Expr → Std.HashMap Expr Expr :=
  if e.isAppOfArity ``Prod.mk 4 then
    subterms (e.getArg! 2) (mkProj ``Prod 0 v) ∘ subterms (e.getArg! 3) (mkProj ``Prod 1 v)
  else (·.insert e v)

/-- `req` is expected to show an application of a metavariable to world
and raw observations, pointwise in the ultra-index. -/
private def inspect (req : Expr) {α : Type} (k : Expr → MVarId → Expr → Expr → MetaM α) :
    MetaM α :=
  withLocalDeclD `i (mkConst ``UIdx) fun i => do
    let .app (.app (.mvar m) u) z ← showWorld (mkApp req i)
      | throwError "expected ?f world data in {req}"
    k i m u z

/-- Fill the metavariable in `req` based on a raw result `actual`:
abstract world and observations (possibly given as tuples). -/
private def fill (req actual : Expr) : MetaM Unit := do
  let (m,val) ← inspect req fun i m u z => do
    let rhs ← showWorld (mkApp actual i)
    let ty ← instantiateMVars (← m.getType)
    forallBoundedTelescope ty (some 2) fun xs _ => do
      let #[u',z'] := xs | throwError "expected two arguments"
      let table := (subterms z z' {}).insert u u'
      let val := rhs.replace (table[·]?)
      return (m, ← mkLambdaFVars xs val)
  unless (← m.isAssignable) do throwError "cannot assign {mkMVar m}"
  m.withContext do
    let lctx ← getLCtx
    if val.hasExprMVar || val.hasAnyFVar (!lctx.contains ·) then
      throwError "bad dependencies in signal"
    Meta.check val
    unless ← isDefEq (mkMVar m) val do throwError "cannot fill with {val}"

open ZoomCalc.ZRead

private def makeRules (hints : Array Expr) : MetaM Rules := withTransparency .implicit do
  let mut rules : Rules := {}
  for e in hints.reverse do
    let e ← instantiateMVars e
    let ty ← instantiateMVars (← inferType e)
    ground e
    ground ty
    let k ← ruleKey ty
    rules := rules.alter k (fun l => some (e :: l.getD []))
  return rules

private def solve (g : ZRead.Goal) (rules : Rules) : MetaM (Expr × List MVarId) :=
    withTransparency .implicit do
  -- Use the synthesis mode of zread, requesting a fresh raw output
  -- and avoiding dependencies on port, zoom, etc.
  let scope ← inspect g.raw fun _ m _ _ => do return (← m.getDecl).lctx
  let lctx ← getLCtx
  let c : Ctx := {
    rules, lctx
    insts := ← getLocalInstances
    table := ZRead.ext.getState (← getEnv)
    forbidden := lctx.getFVarIds.filter (!scope.contains ·) }
  let raw ← mkFreshExprMVar (← inferType g.raw)
  let (result,st) ← (ZRead.solve c #[] { g with raw }).run {}
  let result ← instantiateMVars result
  for mv in ← getMVarsNoDelayed result do
    unless st.goals.contains mv do
      throwError "unresolved metavariable {mkMVar mv}"
  fill g.raw (← instantiateMVars raw)
  return (result, st.goals.toList)

private def lemmaName (p : Expr) : MetaM Name := do
  let unsupported (_ : Unit) := throwError "zsignal: unsupported logic in {p}"
  match_expr p.headBeta with
  | And _ _ => return ``Flashes.both
  | Or _ _ => return ``Flashes.either
  | LT.lt _ _ _ _ => return ``Flashes.lt
  | Not q =>
    match_expr q.headBeta with
    | And _ _ => return ``Flashes.not_and
    | LE.le _ _ _ _ => return ``Flashes.not_le
    | Eq _ _ _ => return ``Flashes.not_eq
    | _ => unsupported ()
  | _ =>
    if p.headBeta.isForall then return ``Flashes.imp
    unsupported ()

private partial def run (rules : Rules) (goal : MVarId) : MetaM (List MVarId) :=
    withIncRecDepth do
  let (_,m) ← goal.intros
  m.withContext do
    let target ← instantiateMVars (← m.getType)
    match_expr target with
    | Port.Scale _ _ _ _ _ =>
      withReducible m.assumption
      return []
    | Flashes _ _ p _ _ =>
      let ms ← m.applyConst (← lemmaName p) (cfg := { newGoals := .nonDependentOnly })
      return (← ms.mapM (run rules)).flatten
    | _ =>
      let some (.reads g) ← ZRead.spec? target
        | throwError "zsignal expected Reads or Flashes, got{indentExpr target}"
      let (e,gs) ← solve g rules
      unless ← withDefault (isDefEq (← m.getType) (← inferType e)) do
        throwError "zsignal: inferred result doesn't match"
      unless !(← m.isAssigned) && (← m.checkedAssign e) do throwError "zsignal assignment failed"
      return gs

/-- Solve a flashing or reading goal and synthesize the output signal.
Syntax as `zread [h, ...]`. -/
scoped syntax "zsignal" (" [" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| zsignal $[[$hints,*]]?) => withMainContext do
  let hints ← if let some hs := hints then
    hs.getElems.mapM fun h => elabTerm h none
  else pure #[]
  let rules ← makeRules hints
  replaceMainGoal (← run rules (← getMainGoal))

end
end ZSignal

variable [Request] [Design] [Block]

open scoped ZSignal

example
    (cs : ∀ [Zoom] (a : K), Cart.size a = |a|)
    (b : Persists (fun p => p.pow 0 < p.pow (-1)))
    (hp : ∀ x : K, |x| ≤ standard.pow 0 → x*x < standard.pow (-1)) :
    Persists (fun p => ∀ x : K, |x| ≤ p.pow 0 → x*x < p.pow (-1)) := by
  apply Persists.of_flashes hp
  apply (Persists.scale.and b).mono
  rintro _ p ⟨h,hb⟩
  apply Flashes.all h (fun r => r.size) (-1)
  · intro a fa
    push Not at fa
    rw [cs]
    exact fa.1.trans_lt hb
  intro a x r
  zsignal [r, h.reads_pow]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
