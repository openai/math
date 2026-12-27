module

public import OAI.NumberTheory.BirchSwinnertonDyer.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Comparison

/-!
# Comparison maps on tensor products of subobjects
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Limits BSD.SharedCat

variable {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [MonoidalCategory C] [MonoidalCategory D]
  [TensorRightExact D]
  (F : C ⥤ D) {ι : Type*} [Finite ι] {X : ι → C}

omit [Abelian C] [MonoidalCategory C] in
private theorem tensorAll_fmap (A : ∀ i, Subobject (X i)) :
    tensorAll (fun i => fmap F (A i)) =
      imageSubobject (tensorPi.map (fun i => F.map (A i).arrow)) :=
  tensorAll_image _

/-- Lax monoidal compatibility. -/
theorem le_fmap_tensorAll [F.LaxMonoidal] (A : ∀ i, Subobject (X i)) :
    push (tensorPi.μ F X) (tensorAll (fun i => fmap F (A i))) ≤
      fmap F (tensorAll A) := by
  rw [tensorAll_fmap, ← image_comp, tensorPi.μ_natural, tensorAll_def]
  exact (imageSubobject_comp_le _ _).trans (image_le_fmap _ _)

variable [F.PreservesEpimorphisms]

/-- Oplax monoidal compatibility. -/
theorem push_δ_fmap_tensorAll_le [F.OplaxMonoidal] (A : ∀ i, Subobject (X i)) :
    push (tensorPi.δ F X) (fmap F (tensorAll A)) ≤
      tensorAll (fun i => fmap F (A i)) := by
  rw [tensorAll_fmap, tensorAll_def, fmap_image, ← image_comp, ← tensorPi.δ_natural]
  exact imageSubobject_comp_le _ _

variable [F.Monoidal]

/-- Monoidal compatibility. -/
theorem fmap_tensorAll (A : ∀ i, Subobject (X i)) :
    fmap F (tensorAll A) =
      push (tensorPi.μ F X) (tensorAll (fun i => fmap F (A i))) := by
  rw [tensorAll_fmap, ← image_comp, tensorPi.μ_natural, image_comp_epi,
    tensorAll_def, fmap_image]

theorem push_δ_fmap_tensorAll (A : ∀ i, Subobject (X i)) :
    push (tensorPi.δ F X) (fmap F (tensorAll A)) =
      tensorAll (fun i => fmap F (A i)) := by
  rw [fmap_tensorAll, ← push_comp, tensorPi.μ_δ, push_id]

theorem fmap_cylinder (i : ι) (A : Subobject (X i)) :
    fmap F (cylinder X i A) =
      push (tensorPi.μ F X) (cylinder (fun i => F.obj (X i)) i (fmap F A)) := by
  classical
  rw [cylinder_def, fmap_tensorAll]
  congr 1
  symm
  exact cylinder_eq _ _ _ (by simp) (fun j h => by simp [h])

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
