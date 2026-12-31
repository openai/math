module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoMatcalc

/-!
# Rigid matrix calculations

A shorthand for matcalc in the fixed-period, rapidly decreasing
domain SwiftC, automatically generating associativity hints via
charge. Use on **ordinary** (not eventual) equations with matrix
and vector atoms of types COp, CField; requires [Period]. Syntax
as matcalc, except that the optional list after 'using' is of charge
hints, and the command is named matrigid. Requires charge (with
-relax, i.e. exact cost matches) to solve all Rigid and SwiftC goals.

Implementation simple: first parse the problem using matcalc internals
to collect the atom table; then call the solve method with all hints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public meta section

open Lean Meta Elab Tactic

private def letters (target : Expr) (rules : Array Expr) : MetaM (Array Letter) :=
  withConfig (fun _ => {}) <|
    withLocalDeclD `u (mkConst ``Ultra.UIdx) fun u =>
      (do
          discard <| equation u target
          for h in rules do
            discard <| equation u (← instantiateMVars (← inferType h))
          return (← get).letters : M _).run' {}

/-- A typing hint for a rigid atom or swift vector. -/
private def rigidHints (ctx : Charge.Context) (l : Letter) : MetaM (Array Expr) := do
  let .lam _ _ x _ := l.raw | throwError "matrigid: unexpected atom"
  if x.hasLooseBVars then throwError "matrigid: not for eventual identities"
  match l.kind with
  | .mat _ =>
    let h ← prove (← mkAppM ``Rigid #[x])
    return #[← mkAppM ``Rigid.ready #[h]]
  | .vec _ =>
    let q ← mkAppM ``SwiftC #[x]
    let h ← prove q
    let test := mkAppN (mkConst ``TestDom.swiftDom) q.getAppArgs.pop
    return #[test, ← mkAppM ``SwiftC.ready #[h]]
  | _ => throwError "matrigid: expected COp and CField atoms"
where
  prove (q : Expr) : MetaM Expr := do
    let g ← mkFreshExprSyntheticOpaqueMVar q
    let gs ← Charge.solve ctx #[g.mvarId!]
    unless gs.isEmpty do
      let rem ← gs.mapM fun v => v.withContext do
        return m!"{← v.getType}"
      throwError "matrigid: charge failed for {q} (remaining: {rem})"
    instantiateMVars g

/-- Shortcut for matcalc in the Rigid domain; using passes hints to charge. -/
scoped syntax (name := rigidTac) &"matrigid" Lean.Parser.Tactic.optConfig (" [" term,* "]")?
  (ppSpace &"subtracting" " [" term,* "]")? (" using " "[" term,* "]")? : tactic

@[tactic rigidTac] def evalRigid : Tactic
  | `(tactic| matrigid $cfg $[[$rs,*]]? $[subtracting [$ss,*]]? $[using [$hs,*]]?) =>
    withMainContext do
      let config ← elabConfig cfg
      let goal ← getMainGoal
      let rules ← elabBatch rs
      let subs ← elabBatch ss
      let target ← checkedInput (← goal.getType)
      let ls ← letters target (subs ++ rules)
      let ctx ← Charge.mkContext (hs.map (·.getElems) |>.getD #[]) { relax := false }
      let hints ← ls.flatMapM (m := MetaM) (rigidHints ctx)
      let proof ← solve config target rules subs hints
      goal.checkNotAssigned `matrigid
      unless ← goal.checkedAssign proof do throwError "matrigid: assignment failed"
      replaceMainGoal []
  | _ => throwUnsupportedSyntax

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matcalc
