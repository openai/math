module

public import OAI.NumberTheory.Langlands.CForm.COperations

/-! # Meets and joins via diagonal sequence

In particular allows the Jensen operations `sum`, `project`, `restrict` on cells
to include meets or joins combining different components.
-/

public section

namespace OAI.NumberTheory.Langlands.CForm

open Geometry.Langlands.Finish

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] {P : FG C}

lemma diagonal_join (x y : CForm P) :
    project (LForm.short_diag P).epic (sum x y) = x ⊔ y := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp
  rfl

lemma diagonal_meet (x y : CForm P) :
    restrict (LForm.short_diag P).monic (sum x y) = x ⊓ y := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp
  rfl

end OAI.NumberTheory.Langlands.CForm
