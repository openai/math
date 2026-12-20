module

public meta import Lean.Elab.Tactic.ElabTerm

/-! A local instance binding that preserves inlining for data-producing tactics. -/

public meta section

open Lean Elab Meta Parser.Term Tactic

/-- Bind an instance with `let` in a proof and inline it with `letI` when constructing data. -/
elab "proof_local_instance" c:letConfig d:letDecl : tactic => do
  let proposition ← withMainContext do
    isProp (← getMainTarget)
  if proposition then
    evalTactic (← `(tactic| let $c:letConfig $d:letDecl))
  else
    evalTactic (← `(tactic| letI $c:letConfig $d:letDecl))
