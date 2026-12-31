module

public import OAI.NumberTheory.Langlands.Ac

/-!
# Reassociation syntax for lightweight categories
Inspired by Mathlib.Tactic.CategoryTheory.Reassoc.
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

public theorem Mor.postcomp {C : Ac} {X Y : C} {f g : Mor X Y} (p : f = g) {Z : C}
    (h : Mor Y Z) : f ≫ₐ h = g ≫ₐ h :=
  congrArg (· ≫ₐ h) p

public meta section

open Lean Meta Elab Term

/-- Elaborate a proof of an arrow equality (possibly with binders), postcompose and
normalize. -/
def elabReassoc (postcomp : Name) (laws : List Name) (proof : TSyntax `term) :
    TermElabM Expr := do
  let lemmaExpr ← withSynthesizeLight <| elabTerm proof none
  forallTelescopeReducing (← inferType lemmaExpr) fun xs _ => do
    let applied ← mkAppM postcomp #[mkAppN lemmaExpr xs]
    let normalized ← simpType (fun t => simpOnlyNames laws t { decide := false }) applied
    mkLambdaFVars xs normalized

namespace Ac

/-- E.g. `rw [raₐ% e]`: if `e : ∀ ..., f ≫ₐ g = h`,
conclusion becomes `∀ {_} k, f ≫ₐ g ≫ₐ k = h ≫ₐ k`.
Removes identities. -/
scoped elab "raₐ% " e:term : term =>
  elabReassoc ``Mor.postcomp [``Mor.aid_seq, ``Mor.seq_aid, ``Mor.seq_assoc] e

end Ac

end

end OAI.NumberTheory.Langlands
