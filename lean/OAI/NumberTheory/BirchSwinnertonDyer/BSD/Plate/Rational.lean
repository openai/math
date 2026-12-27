module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR

/-!
# Optional rational scalar instances on forms

Blades are already complex and real algebras. This file adds an explicit
`Algebra ℚ` instance, hence on raw forms as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable {E : Type} [AddCommGroup E] [Module ℝ E]

instance : Algebra ℚ (Blade E) :=
  Algebra.compHom _ (algebraMap ℚ ℂ)

namespace Stage

variable {X : Type} [TopologicalSpace X] (M : Stage X)

instance : Algebra ℚ M.dR :=
  (inferInstance : Algebra ℚ M.smoothForms)

@[simp] lemma dR_smul_rat_val (a : M.dR) (c : ℚ) : (c • a).val = c • a.val := rfl

instance : M.dR.Linear ℚ where
  d_smul r x := (M.smoothD.restrictScalars ℚ).map_smul r x
  part_smul i r x := ((M.smoothTotal.part i).restrictScalars ℚ).map_smul r x

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
