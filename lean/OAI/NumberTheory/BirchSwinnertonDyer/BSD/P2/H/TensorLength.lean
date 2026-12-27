module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}

open BSD.SharedCat Subobject

local infixr:70 " ⊗ₛ " => Subobject.tensor

variable (d : Depth A)

theorem redTensor_spec [Bundle X] [Bundle Y] {U : Cut X} {V : Cut Y}
    (hu : Rational U) (hv : Rational V) :
    (d.spec (U ⊗ₖ V)).push (d.redTensor X Y).hom = d.spec U ⊗ₛ d.spec V := by
  rw [spec, hu.sat_tensor hv, ← push_comp, π_redTensor_hom, push_tensor]
  rfl

theorem spec_sup_tensor [Bundle X] [Bundle Y] {U : Cut X} {V : Cut Y}
    (hu : Rational U) (hv : Rational V) :
    d.spec (U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V) = d.spec (U ⊗ₖ ⊤) ⊔ d.spec (⊤ ⊗ₖ V) := by
  rw [spec, hu.sat_sup_tensor hv, push_sup,
      spec, hu.sat_tensor_top, spec, hv.sat_top_tensor]

theorem redLeft_push (S : Subobject X) (T : Subobject Y) :
    ((S ⊗ₛ T).push (d.π _)).push (d.redLeft X Y).hom =
      S.push (d.π X) ⊗ₛ T := by
  rw [← push_comp, π_redLeft_hom, push_tensor_whiskerRight]

theorem redLeft_spec {U : Cut X} (hu : Rational U) (Y : A.C) [Bundle Y] :
    (d.spec (U ⊗ₖ (⊤ : Cut Y))).push (d.redLeft X Y).hom =
      d.spec U ⊗ₛ ⊤ := by
  rw [spec, hu.sat_tensor_top, redLeft_push]
  rfl

theorem redRight_push (S : Subobject X) (T : Subobject Y) :
    ((S ⊗ₛ T).push (d.π _)).push (d.redRight X Y).hom =
      S ⊗ₛ T.push (d.π Y) := by
  rw [← push_comp, π_redRight_hom, push_tensor_whiskerLeft]

theorem redRight_spec (X : A.C) [Bundle X] {V : Cut Y} (hv : Rational V) :
    (d.spec ((⊤ : Cut X) ⊗ₖ V)).push (d.redRight X Y).hom =
      ⊤ ⊗ₛ d.spec V := by
  rw [spec, hv.sat_top_tensor, redRight_push]
  rfl

@[reassoc]
lemma redTensorMap_id_left (X : A.C) (f : d.red Y ⟶ d.red Z) :
    d.redTensorMap (𝟙 (d.red X)) f ≫ (d.redRight ..).hom =
      (d.redRight ..).hom ≫ (X ◁ f) := by
  have key (Y : A.C) :
      (d.redRight X Y).hom ≫ (d.π X ▷ d.red Y) = (d.redTensor X Y).hom := by
    rw [← cancel_epi (d.π _), π_redRight_hom_assoc, π_redTensor_hom, tensorHom_def']
  rw [← cancel_mono (d.π X ▷ d.red Z)]
  rw [Category.assoc, key, redTensorMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← key, Category.assoc, ← tensorHom_def', id_tensorHom, tensorHom_def]

lemma image_redTensorMap (f : d.red X ⟶ d.red Y) {W : A.C} (g : d.red Z ⟶ d.red W) :
    (imageSubobject (d.redTensorMap f g)).push (d.redTensor ..).hom =
      imageSubobject f ⊗ₛ imageSubobject g := by
  rw [← image_comp, redTensorMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, image_comp_epi]
  rw [← push_top f, ← push_top g, ← push_tensor]
  simp [push_top]

lemma image_redTensorMap_id_right (f : d.red X ⟶ d.red Y) (Z : A.C) :
    (imageSubobject (d.redTensorMap f (𝟙 (d.red Z)))).push (d.redLeft ..).hom =
      imageSubobject f ⊗ₛ ⊤ := by
  rw [← image_comp, redTensorMap_id_right, image_comp_epi, ← push_top f,
    ← push_tensor_whiskerRight]
  simp [push_top]

lemma image_redTensorMap_id_left (Z : A.C) (f : d.red X ⟶ d.red Y) :
    (imageSubobject (d.redTensorMap (𝟙 (d.red Z)) f)).push (d.redRight ..).hom =
      ⊤ ⊗ₛ imageSubobject f := by
  rw [← image_comp, redTensorMap_id_left, image_comp_epi, ← push_top f,
    ← push_tensor_whiskerLeft]
  simp [push_top]

end Depth

open BSD.SharedCat Subobject
local infixr:70 " ⊗ₛ " => Subobject.tensor
variable {X Y : A.C}

theorem size_tensor_top [Torsion X] (S : Subobject X) (Y : A.C) [Bundle Y] :
    size (S ⊗ₛ (⊤ : Subobject Y)) = size S * mass Y := by
  rw [size_eq_subdeg, size_eq_subdeg, subdeg_tensor_top, Torsion.mass_zero inferInstance]
  ring

theorem size_top_tensor (X : A.C) [Bundle X] [Torsion Y] (S : Subobject Y) :
    size ((⊤ : Subobject X) ⊗ₛ S) = mass X * size S := by
  rw [size_eq_subdeg, size_eq_subdeg, subdeg_top_tensor,
    show mass (S : A.C) = 0 from Torsion.mass_zero inferInstance]
  ring

theorem dirDist_tensor_top [Torsion X] (S T : Subobject X) (Y : A.C) [Bundle Y] :
    dirDist (S ⊗ₛ (⊤ : Subobject Y)) (T ⊗ₛ ⊤) = dirDist S T * mass Y := by
  rw [dirDist_eq_size_sup_sub, ← sup_tensor, size_tensor_top,
    size_tensor_top, dirDist_eq_size_sup_sub, sub_mul]

theorem dirDist_top_tensor (X : A.C) [Bundle X] [Torsion Y] (S T : Subobject Y) :
    dirDist ((⊤ : Subobject X) ⊗ₛ S) (⊤ ⊗ₛ T) = mass X * dirDist S T := by
  rw [dirDist_eq_size_sup_sub, ← tensor_sup, size_top_tensor,
    size_top_tensor, dirDist_eq_size_sup_sub, mul_sub]

private theorem size_push_mono [Torsion X] [Torsion Y] (f : X ⟶ Y) [Mono f]
    (S : Subobject X) : size (S.push f) = size S := by
  rw [size_eq_subdeg, subdeg_push_mono, size_eq_subdeg]

private theorem dirDist_push_mono [Torsion X] [Torsion Y] (f : X ⟶ Y) [Mono f]
    (S T : Subobject X) :
    dirDist (S.push f) (T.push f) = dirDist S T := by
  rw [dirDist_eq_size_sup_sub, ← push_sup, size_push_mono, size_push_mono,
      dirDist_eq_size_sup_sub]

namespace Depth

variable (d : Depth A)

theorem size_image_redTensorMap_id_right (f : d.red X ⟶ d.red Y) (Z : A.C) [Bundle Z] :
    size (imageSubobject (d.redTensorMap f (𝟙 (d.red Z)))) =
      size (imageSubobject f) * mass Z := by
  rw [← size_push_mono (d.redLeft ..).hom, image_redTensorMap_id_right, size_tensor_top]

theorem size_image_redTensorMap_id_left (Z : A.C) [Bundle Z] (f : d.red X ⟶ d.red Y) :
    size (imageSubobject (d.redTensorMap (𝟙 (d.red Z)) f)) =
      mass Z * size (imageSubobject f) := by
  rw [← size_push_mono (d.redRight ..).hom, image_redTensorMap_id_left, size_top_tensor]

theorem gap_tensor_top (S T : Subobject X) (Y : A.C) [Bundle Y] :
    d.gap (S ⊗ₛ (⊤ : Subobject Y)) (T ⊗ₛ ⊤) = d.gap S T * mass Y := by
  rw [gap, ← dirDist_push_mono (d.redLeft ..).hom,
    redLeft_push, redLeft_push, dirDist_tensor_top]
  rfl

theorem gap_top_tensor (X : A.C) [Bundle X] (S T : Subobject Y) :
    d.gap ((⊤ : Subobject X) ⊗ₛ S) (⊤ ⊗ₛ T) = mass X * d.gap S T := by
  rw [gap, ← dirDist_push_mono (d.redRight ..).hom,
    redRight_push, redRight_push, dirDist_top_tensor]
  rfl

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
