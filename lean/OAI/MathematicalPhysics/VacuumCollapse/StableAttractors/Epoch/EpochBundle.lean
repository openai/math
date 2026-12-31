module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochUsually

/-!
# Bundle typical-epoch hypotheses for a group of lemmas

```lean
epoch_bundle Desk where
  use_wave := wave
  law := tuned 10
```

Here `wave : Usually WaveSpec`, `tuned (ε:ℝ) : Usually ...`.
This is a shorthand for:

```lean
class Desk [Epoch] : Prop where
  use_wave : WaveSpec
  law : ...

theorem Desk.usually : Usually Desk := ...
```

Now for internal lemmas you can `variable [Epoch] [Desk]`, and discharge at module boundary
via `generic e => have : Desk := demand% Desk.usually; ...`.

Use in private sections for a private bundle, public for public.
No section variables. As for `demand%`, supply explicit parameters and
avoid name collisions or inference of Epoch-specific arguments
(the terms are re-elaborated in scopes with earlier fields and Epoch).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch

set_option autoImplicit false

public meta section
open scoped Tactic.Generic

open Lean Meta Elab

/-- Given a proof of `Usually P`, return the proposition `P` here (unproven). -/
scoped elab "today% " h:term : term => do
  let pf ← Term.elabTermAndSynthesize h none
  let ty ← instantiateMVars (← inferType pf)
  let some u ← whnfUntil ty ``Usually | throwError "expected Usually, got {ty}"
  let #[pred] := u.getAppArgs | throwError "expected Usually P"
  return (mkApp pred (← synthInstance (mkConst ``Epoch))).headBeta

open Lean.Parser Lean.Parser.Command

syntax stockEntry := ident " := " term

/-- Bundle typical-epoch hypotheses as a class. -/
scoped macro "epoch_bundle " cls:ident " where" entries:(many1Indent(ppLine stockEntry))
    : command => do
  let mut fields := #[]
  let mut proofs := #[]
  for f in entries.raw.getArgs do
    let `(stockEntry| $nm:ident := $h) := f | Macro.throwUnsupported
    fields := fields.push (← `(structSimpleBinder| $nm:ident : today% $h))
    proofs := proofs.push (← `(demand% $h))
  let name := mkIdentFrom cls (cls.getId ++ `usually)
  let slots := Syntax.mkNumLit (toString proofs.size)
  `(class $cls:ident [Epoch] : Prop where
      $[$fields:structSimpleBinder]*
    theorem $name:ident : Usually $cls := by
      generic[$slots] ep => exact ⟨$proofs,*⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch
