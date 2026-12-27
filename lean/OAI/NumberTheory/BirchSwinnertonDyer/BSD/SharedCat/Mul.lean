module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Rank of a binary direct sum, rank of a tensor product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {X Y Z W : C}

theorem rk_biprod_map (f : X ⟶ Y) (g : Z ⟶ W) :
    rk (biprod.map f g) = rk f + rk g := by
  rw [rk_eq_len_image f, rk_eq_len_image g]
  have h : biprod.map f g =
      biprod.map (factorThruImage f) (factorThruImage g) ≫
      biprod.map (image.ι f) (image.ι g) := by ext <;> simp
  rw [h, rk_epi_comp, rk_of_mono, len_biprod]

variable [MonoidalCategory C] [Length.Multiplicative C]

theorem len_tensor_obj (X Y : C) : len (X ⊗ Y) = len X * len Y :=
  Length.Multiplicative.len_tensor X Y

variable [TensorExact C]

theorem rk_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    rk (f ⊗ₘ g) = rk f * rk g := by
  rw [rk_eq_len_image f, rk_eq_len_image g]
  have h : f ⊗ₘ g =
      (factorThruImage f ⊗ₘ factorThruImage g) ≫ (image.ι f ⊗ₘ image.ι g) := by simp
  rw [h, rk_epi_comp, rk_of_mono, len_tensor_obj]

theorem rk_whiskerLeft (X : C) (g : Z ⟶ W) :
    rk (X ◁ g) = len X * rk g := by simpa using rk_tensorHom (𝟙 X) g

theorem rk_whiskerRight (f : X ⟶ Y) (W : C) :
    rk (f ▷ W) = rk f * len W := by simpa using rk_tensorHom f (𝟙 W)

theorem size_tensor (S : Subobject X) (T : Subobject Y) :
    size (S.tensor T) = size S * size T := by
  rw [Subobject.tensor, size_imageSubobject, rk_tensorHom, rk_arrow, rk_arrow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
