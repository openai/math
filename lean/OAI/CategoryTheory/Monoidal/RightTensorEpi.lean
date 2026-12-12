import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
A morphism that remains epic after tensoring on the right retains this property under composition
and tensor products.
-/

namespace OAI.CategoryTheory.Monoidal

open _root_.CategoryTheory Category MonoidalCategory BraidedCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z W : C}

def RightTensorEpi (f : X ⟶ Y) : Prop := ∀ A, Epi (f ▷ A)

namespace RightTensorEpi

variable {f : X ⟶ Y}

lemma of_isIso (f : X ⟶ Y) [IsIso f] : RightTensorEpi f := fun _ => inferInstance

lemma comp {g : Y ⟶ Z} (hf : RightTensorEpi f) (hg : RightTensorEpi g) :
    RightTensorEpi (f ≫ g) := by
  intro A
  have := hf A; have := hg A
  rw [comp_whiskerRight]
  infer_instance

lemma of_fac {g : Z ⟶ X} {h : Z ⟶ Y} (e : g ≫ f = h) (hh : RightTensorEpi h) :
    RightTensorEpi f := by
  intro A
  have := hh A
  exact epi_of_epi_fac ((comp_whiskerRight g f A).symm.trans (by rw [e] : _ = h ▷ A))

lemma epi (hf : RightTensorEpi f) : Epi f := by
  have := hf (𝟙_ C)
  exact epi_of_epi_fac (rightUnitor_naturality f).symm

lemma cancel (hf : RightTensorEpi f) {g h : Y ⟶ Z} (e : f ≫ g = f ≫ h) : g = h := by
  have := hf.epi
  exact (cancel_epi f).mp e

lemma right (hf : RightTensorEpi f) (A : C) : RightTensorEpi (f ▷ A) := by
  intro B
  have := hf (A ⊗ B)
  have e : f ▷ A ▷ B =
      (α_ X A B).hom ≫ f ▷ (A ⊗ B) ≫ (α_ Y A B).inv := by
    rw [← associator_naturality_left_assoc, Iso.hom_inv_id, comp_id]
  rw [e]
  infer_instance

variable [BraidedCategory C]

lemma left (hf : RightTensorEpi f) (A : C) : RightTensorEpi (A ◁ f) :=
  .of_fac (braiding_naturality_left f A).symm ((hf.right A).comp (.of_isIso _))

lemma tensor {g : Z ⟶ W} (hf : RightTensorEpi f) (hg : RightTensorEpi g) :
    RightTensorEpi (f ⊗ₘ g) := by
  rw [tensorHom_def]; exact (hf.right Z).comp (hg.left Y)

end RightTensorEpi

end OAI.CategoryTheory.Monoidal
