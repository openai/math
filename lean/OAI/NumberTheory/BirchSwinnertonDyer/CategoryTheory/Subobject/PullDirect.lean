module

public import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum

/-!
# Pulling back a direct sum
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Limits

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type} [Fintype I] {Y : C} {X : I → C}

theorem pull_lift_directSum (f : ∀ i, Y ⟶ X i) (S : ∀ i, Subobject (X i)) :
    pull (biproduct.lift f) (directSum S) = Finset.univ.inf fun i => pull (f i) (S i) := by
  apply eq_of_forall_le_iff
  intro U
  rw [← push_le_iff_le_pull, ← gc_push_π_directSum]
  simp [Pi.le_def, ← push_le_iff_le_pull, ← push_comp]

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer
