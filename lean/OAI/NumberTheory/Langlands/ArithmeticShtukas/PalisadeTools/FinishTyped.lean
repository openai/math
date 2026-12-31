module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Check

/-!
# `finish_typed`: finish certain goals by type ascription

Only needed for performance at the deeply dependent recore-year boundary,
when an already elaborating term has a type definitionally equal to
the target but the *unification* to establish this is very expensive.
Targets fully elaborated, not holes. Use
`finish_typed t`: elaborates `t` **without** passing it an expected type.
Use `exact` instead when it's fast enough.

Generates just the identity application `@id Goal t` and
assigns. We include an immediate diagnostic kernel typecheck of that term
(before calling assign), since, by design, we're aiming *not* to ask the
elaborator's unifier to solve this particular problem.

Of course the resulting proof is kernel-checked in the normal way like any
other tactic-generated proof.
-/

public meta section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools

open Lean Meta Elab Tactic

scoped elab "finish_typed " t:term : tactic =>
  withMainContext do
    let m ← getMainGoal
    let e ← instantiateMVars (← elabTerm t none)
    let goal ← getMainTarget
    let term ← instantiateMVars (mkApp2 (.const ``id [← getLevel goal]) goal e)
    if term.hasMVar then throwError "requires fully specified term and target"
    let xs ← instantiateLCtxMVars (← getLCtx)
    for x in xs do
      if x.type.hasMVar || (x.value? true).any (·.hasMVar) then
        throwError "requires fully specified context ({x.userName})"
    Meta.withLCtx' xs do
      checkWithKernel term
    if ← m.isAssigned then throwError "goal already assigned"
    m.assign term
    replaceMainGoal []

end OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools
