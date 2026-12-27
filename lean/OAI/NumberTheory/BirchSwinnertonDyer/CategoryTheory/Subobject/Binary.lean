module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Binary tensors of subobjects

In an abelian category with right exact monoidal product:
* Compute tensors by presentations (`tensor_image`); functoriality (`push_tensor`).
* Vanishing and join formulas in each variable.

When all objects are flat:
* Independence of cylinders (`tensor_eq_inf`).
* Preservation of meets of pairs (`tensor_inf_inf`).
* Kernel and pullback formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open CategoryTheory Limits MonoidalCategory
open BSD.SharedCat

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] {X X' Y Y' Z : C}

lemma tensor_def (A : Subobject X) (B : Subobject Y) :
    A.tensor B = imageSubobject (A.arrow ⊗ₘ B.arrow) := rfl

lemma tensor_mk (f : X ⟶ X') (g : Y ⟶ Y') [Mono f] [Mono g] :
    (mk f).tensor (mk g) = imageSubobject (f ⊗ₘ g) := by
  rw [tensor_def, ← underlyingIso_hom_comp_eq_mk, ← underlyingIso_hom_comp_eq_mk g,
    ← tensorHom_comp_tensorHom, image_comp_epi]

-- Bridge lemmas to unary functors; note functor objects defeq only at .default transparency.
lemma tensor_top (A : Subobject X) (Y : C) :
    A.tensor (⊤ : Subobject Y) = fmap (tensorRight Y) A := by
  rw [top_eq_id, ← mk_arrow A, tensor_mk, tensorHom_id, fmap_mk]
  rfl

lemma top_tensor (X : C) (B : Subobject Y) :
    (⊤ : Subobject X).tensor B = fmap (tensorLeft X) B := by
  rw [top_eq_id, ← mk_arrow B, tensor_mk, id_tensorHom, fmap_mk]
  rfl

@[simp] lemma tensor_top_top (X Y : C) :
    (⊤ : Subobject X).tensor (⊤ : Subobject Y) = ⊤ := by
  rw [tensor_top, fmap_top]

lemma tensor_via_right (A : Subobject X) (B : Subobject Y) :
    A.tensor B = push (X ◁ B.arrow) (fmap (tensorRight (B : C)) A) := by
  rw [tensor_def, tensorHom_def, image_comp]
  rfl

lemma tensor_via_left (A : Subobject X) (B : Subobject Y) :
    A.tensor B = push (A.arrow ▷ Y) (fmap (tensorLeft (A : C)) B) := by
  rw [tensor_def, tensorHom_def', image_comp]
  rfl

lemma push_tensor_braiding [BraidedCategory C] (A : Subobject X) (B : Subobject Y) :
    push (β_ X Y).hom (A.tensor B) = B.tensor A := by
  rw [tensor_def, ← image_comp, BraidedCategory.braiding_naturality, image_comp_epi, tensor_def]

lemma push_top_tensor_leftUnitor (A : Subobject X) :
    push (λ_ X).hom ((⊤ : Subobject (𝟙_ C)).tensor A) = A := by
  rw [top_tensor]
  exact (push_fmap_of_natTrans (leftUnitorNatIso C).hom A).trans (fmap_id _)

lemma push_tensor_top_rightUnitor (A : Subobject X) :
    push (ρ_ X).hom (A.tensor (⊤ : Subobject (𝟙_ C))) = A := by
  rw [tensor_top]
  exact (push_fmap_of_natTrans (rightUnitorNatIso C).hom A).trans (fmap_id _)

section Right
variable [TensorRightExact C]

lemma tensor_image (f : X ⟶ X') (g : Y ⟶ Y') :
    (imageSubobject f).tensor (imageSubobject g) = imageSubobject (f ⊗ₘ g) := by
  rw [imageSubobject, imageSubobject, tensor_mk,
    ← image_comp_epi (factorThruImage f ⊗ₘ factorThruImage g),
    tensorHom_comp_tensorHom, image.fac, image.fac]

lemma push_tensor (f : X ⟶ X') (g : Y ⟶ Y') (A : Subobject X) (B : Subobject Y) :
    push (f ⊗ₘ g) (A.tensor B) = (A.push f).tensor (B.push g) := by
  rw [tensor_def, ← image_comp, tensorHom_comp_tensorHom, ← tensor_image]
  rfl

lemma push_tensor_whiskerRight (f : X ⟶ X') (A : Subobject X) (B : Subobject Y) :
    push (f ▷ Y) (A.tensor B) = (A.push f).tensor B := by
  rw [← tensorHom_id, push_tensor, push_id]

lemma push_tensor_whiskerLeft (g : Y ⟶ Y') (A : Subobject X) (B : Subobject Y) :
    push (X ◁ g) (A.tensor B) = A.tensor (B.push g) := by
  rw [← id_tensorHom, push_tensor, push_id]

lemma push_tensor_associator (A : Subobject X) (B : Subobject Y) (D : Subobject Z) :
    push (α_ X Y Z).hom ((A.tensor B).tensor D) = A.tensor (B.tensor D) := by
  have h {W : C} (S : Subobject W) : S = imageSubobject S.arrow := by
    rw [imageSubobject_mono, mk_arrow]
  rw [h A, h B, h D]
  simp only [tensor_image, ← image_comp, associator_naturality, image_comp_epi]

@[simp] lemma tensor_bot (A : Subobject X) (Y : C) : A.tensor (⊥ : Subobject Y) = ⊥ := by
  rw [tensor_via_left, fmap_bot]
  exact push_bot _

@[simp] lemma bot_tensor (X : C) (B : Subobject Y) : (⊥ : Subobject X).tensor B = ⊥ := by
  rw [tensor_via_right, fmap_bot]
  exact push_bot _

lemma tensor_sup (A : Subobject X) (B B' : Subobject Y) :
    A.tensor (B ⊔ B') = A.tensor B ⊔ A.tensor B' := by
  simp only [tensor_via_left, fmap_sup]
  exact push_sup _ _ _

lemma sup_tensor (A A' : Subobject X) (B : Subobject Y) :
    (A ⊔ A').tensor B = A.tensor B ⊔ A'.tensor B := by
  simp only [tensor_via_right, fmap_sup]
  exact push_sup _ _ _

end Right

lemma kernel_whiskerRight (f : X ⟶ X') (Y : C) [TensorFlat Y] :
    kernelSubobject (f ▷ Y) = (kernelSubobject f).tensor (⊤ : Subobject Y) := by
  rw [tensor_top, fmap_kernel]
  rfl

lemma kernel_whiskerLeft (X : C) [TensorFlat X] (g : Y ⟶ Y') :
    kernelSubobject (X ◁ g) = (⊤ : Subobject X).tensor (kernelSubobject g) := by
  rw [top_tensor, fmap_kernel]
  rfl

section Exact
variable [TensorExact C]

lemma tensor_eq_inf (A : Subobject X) (B : Subobject Y) :
    A.tensor B = A.tensor (⊤ : Subobject Y) ⊓ (⊤ : Subobject X).tensor B := by
  suffices h : pull (A.arrow ▷ Y) ((⊤ : Subobject X).tensor B) =
      (⊤ : Subobject (A : C)).tensor B by
    have w : imageSubobject (A.arrow ▷ Y) = A.tensor (⊤ : Subobject Y) := by
      rw [tensor_top]; rfl
    rw [← w, ← push_pull, h, push_tensor_whiskerRight, push_arrow_top]
  rw [← pull_proj_bot B, pull_bot, ← kernel_whiskerLeft, ← kernel_whiskerLeft, ← kernel_comp,
    ← tensorHom_def, tensorHom_def', kernel_comp, kernel_eq_bot_iff.mpr inferInstance, pull_bot]

lemma tensor_inf (A : Subobject X) (B B' : Subobject Y) :
    A.tensor (B ⊓ B') = A.tensor B ⊓ A.tensor B' := by
  simp only [tensor_via_left, fmap_inf]
  exact push_inf _ _ _

lemma inf_tensor (A A' : Subobject X) (B : Subobject Y) :
    (A ⊓ A').tensor B = A.tensor B ⊓ A'.tensor B := by
  simp only [tensor_via_right, fmap_inf]
  exact push_inf _ _ _

lemma tensor_inf_inf (A A' : Subobject X) (B B' : Subobject Y) :
    (A ⊓ A').tensor (B ⊓ B') = A.tensor B ⊓ A'.tensor B' := by
  rw [tensor_eq_inf, inf_tensor, tensor_inf, tensor_eq_inf A B, tensor_eq_inf A' B',
    inf_inf_inf_comm]

lemma pull_tensor (f : X ⟶ X') (g : Y ⟶ Y') (A : Subobject X') (B : Subobject Y') :
    pull (f ⊗ₘ g) (A.tensor B) =
    kernelSubobject (f ⊗ₘ g) ⊔ (A.pull f).tensor (B.pull g) := by
  rw [← pull_push, push_tensor, push_pull, push_pull, tensor_inf_inf, tensor_image,
    ← push_pull, pull_push_of_le (kernel_le_pull _ _)]

lemma pull_tensor_mono (f : X ⟶ X') (g : Y ⟶ Y') [Mono f] [Mono g]
    (A : Subobject X') (B : Subobject Y') :
    pull (f ⊗ₘ g) (A.tensor B) = (A.pull f).tensor (B.pull g) := by
  rw [pull_tensor, kernel_eq_bot_iff.mpr inferInstance, bot_sup_eq]

lemma kernel_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    kernelSubobject (f ⊗ₘ g) =
    (kernelSubobject f).tensor (⊤ : Subobject Y) ⊔ (⊤ : Subobject X).tensor (kernelSubobject g) := by
  rw [tensorHom_def, kernel_comp, kernel_whiskerLeft, ← tensorHom_id, pull_tensor, tensorHom_id,
    kernel_whiskerRight, pull_top, pull_id]

end Exact

section Monoidal

open Functor.LaxMonoidal

variable {D : Type*} [Category* D] [MonoidalCategory D] [Abelian D] [TensorRightExact D]
variable (F : C ⥤ D)

/-- Lax monoidal compatibility. -/
lemma le_fmap_tensor [F.LaxMonoidal] (A : Subobject X) (B : Subobject Y) :
    push (μ F X Y) ((fmap F A).tensor (fmap F B)) ≤ fmap F (A.tensor B) := by
  rw [fmap_def F A, fmap_def F B, tensor_image, ← image_comp, μ_natural, tensor_def]
  exact (imageSubobject_comp_le _ _).trans (image_le_fmap _ _)

/-- Monoidal compatibility. -/
lemma fmap_tensor [F.Monoidal] [F.PreservesEpimorphisms] (A : Subobject X) (B : Subobject Y) :
    fmap F (A.tensor B) = push (μ F X Y) ((fmap F A).tensor (fmap F B)) := by
  rw [fmap_def F A, fmap_def F B, tensor_image, ← image_comp, μ_natural, tensor_def,
    image_comp_epi, fmap_image]

end Monoidal

/-- Canonical map to the underlying object of a tensor product of subobjects.
Epi in general; iso in the flat case (`asIso`). -/
def tensorπ (A : Subobject X) (B : Subobject Y) :
    (A : C) ⊗ (B : C) ⟶ (A.tensor B : C) :=
  factorThruImageSubobject (A.arrow ⊗ₘ B.arrow)

@[reassoc (attr := simp)] lemma tensorπ_arrow (A : Subobject X) (B : Subobject Y) :
    tensorπ A B ≫ (A.tensor B).arrow = A.arrow ⊗ₘ B.arrow :=
  imageSubobject_arrow_comp _

instance (A : Subobject X) (B : Subobject Y) : Epi (tensorπ A B) :=
  show Epi (factorThruImageSubobject (A.arrow ⊗ₘ B.arrow)) from inferInstance

instance (A : Subobject X) (B : Subobject Y) [Mono (A.arrow ⊗ₘ B.arrow)] :
    IsIso (tensorπ A B) := by
  have : Mono (tensorπ A B ≫ (A.tensor B).arrow) := by rw [tensorπ_arrow]; infer_instance
  have := mono_of_mono (tensorπ A B) (A.tensor B).arrow
  exact isIso_of_mono_of_epi _

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
