module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}

variable (d : Depth A)

@[reassoc] lemma tr_tensor (X Y : A.C) :
    d.tr (X ⊗ Y) = (α_ _ _ _).hom ≫ (X ◁ d.tr Y) := by
  unfold tr
  monoidal

@[reassoc] lemma tr_tensor' (X Y : A.C) :
    d.tr (X ⊗ Y) = ((β_ _ _).hom ▷ d.obj) ≫ (α_ _ _ _).hom ≫
      (Y ◁ d.tr X) ≫ (β_ _ _).inv := by
  rw [← tr_tensor_assoc, ← naturality_assoc, Iso.hom_inv_id, Category.comp_id]

lemma Kills.tensor_left {d : Depth A} (h : d.Kills Y) (X : A.C) : d.Kills (X ⊗ Y) := by
  rw [Kills, tr_tensor, h]
  simp

lemma Kills.tensor_right {d : Depth A} (h : d.Kills X) (Y : A.C) : d.Kills (X ⊗ Y) := by
  rw [Kills, tr_tensor', h]
  simp

lemma down_tensor (X Y : A.C) :
    d.down (X ⊗ Y) = imageSubobject (X ◁ d.tr Y) := by
  simp only [down, tr_tensor, Subobject.image_comp_epi]

lemma kernel_whiskerLeft_π (X Y : A.C) :
    kernelSubobject (X ◁ d.π Y) = d.down (X ⊗ Y) := by
  let s := ShortComplex.mk _ _ (d.tr_π Y)
  have hs : s.Exact := (s.exact_iff_image_eq_kernel).mpr (d.kernel_π Y).symm
  let : Epi s.g := inferInstanceAs (Epi (d.π Y))
  have hm := (s.map (tensorLeft X)).exact_of_g_is_cokernel
    (CokernelCofork.mapIsColimit _ hs.gIsCokernel (tensorLeft X))
  rw [down_tensor]
  exact (((s.map (tensorLeft X)).exact_iff_image_eq_kernel).mp hm).symm

lemma kernel_π_whiskerRight (X Y : A.C) :
    kernelSubobject ((d.π X) ▷ Y) = d.down (X ⊗ Y) := by
  apply Subobject.pull_injective (β_ Y X).hom
  rw [← Subobject.kernel_comp, ← BraidedCategory.braiding_naturality_right,
    Subobject.kernel_comp, Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot,
    kernel_whiskerLeft_π]
  rw [← d.push_down_of_epi (β_ Y X).hom, Subobject.pull_push_of_mono]

lemma Kills.isIso_whiskerLeft_π {d : Depth A} (h : d.Kills X) (Y : A.C) :
    IsIso (X ◁ d.π Y) := by
  have : Mono (X ◁ d.π Y) := Subobject.kernel_eq_bot_iff.mp
    ((d.kernel_whiskerLeft_π ..).trans (d.kills_iff_down.mp (h.tensor_right Y)))
  exact isIso_of_mono_of_epi _

lemma Kills.isIso_π_whiskerRight {d : Depth A} (h : d.Kills Y) (X : A.C) :
    IsIso ((d.π X) ▷ Y) := by
  have : Mono ((d.π X) ▷ Y) := Subobject.kernel_eq_bot_iff.mp
    ((d.kernel_π_whiskerRight ..).trans (d.kills_iff_down.mp (h.tensor_left X)))
  exact isIso_of_mono_of_epi _

def descIso (f : X ⟶ Y) [Epi f] (h : kernelSubobject f = d.down X) : d.red X ≅ Y :=
  let g := d.desc f (Subobject.image_le_kernel_iff.mp h.ge)
  have hc : d.π X ≫ g = f := d.π_desc _ _
  have : IsIso g := by
    have : Epi (d.π X ≫ g) := hc ▸ inferInstanceAs (Epi f)
    have : Epi g := epi_of_epi (d.π X) _
    have : Mono g := by
      apply Subobject.kernel_eq_bot_iff.mp
      apply Subobject.pull_injective (d.π X)
      rw [← Subobject.kernel_comp, hc, h, Subobject.pull_bot, kernel_π]
    exact isIso_of_mono_of_epi _
  asIso g

@[reassoc (attr := simp)]
lemma π_descIso_hom (f : X ⟶ Y) [Epi f] (h : kernelSubobject f = d.down X) :
    d.π X ≫ (d.descIso f h).hom = f :=
  d.π_desc _ (Subobject.image_le_kernel_iff.mp h.ge)

/-- Reduction on the right factor. -/
def redRight (X Y : A.C) : d.red (X ⊗ Y) ≅ X ⊗ d.red Y :=
  d.descIso _ (d.kernel_whiskerLeft_π X Y)

/-- Reduction on the left factor. -/
def redLeft (X Y : A.C) : d.red (X ⊗ Y) ≅ d.red X ⊗ Y :=
  d.descIso _ (d.kernel_π_whiskerRight X Y)

instance (X Y : A.C) : IsIso (d.red X ◁ d.π Y) :=
  (d.kills_red X).isIso_whiskerLeft_π _

instance (X Y : A.C) : IsIso ((d.π X) ▷ d.red Y) :=
  (d.kills_red Y).isIso_π_whiskerRight _

@[reassoc (attr := simp)]
lemma π_redRight_hom (X Y : A.C) :
    d.π _ ≫ (d.redRight X Y).hom = X ◁ d.π Y :=
  d.π_descIso_hom _ (d.kernel_whiskerLeft_π X Y)

@[reassoc (attr := simp)]
lemma π_redLeft_hom (X Y : A.C) :
    d.π _ ≫ (d.redLeft X Y).hom = d.π X ▷ Y :=
  d.π_descIso_hom _ (d.kernel_π_whiskerRight X Y)

/-- The tensor compatibility isomorphism for reductions. -/
def redTensor (X Y : A.C) : d.red (X ⊗ Y) ≅ d.red X ⊗ d.red Y :=
  d.redLeft X Y ≪≫ asIso (_ ◁ d.π Y)

@[reassoc (attr := simp)]
lemma π_redTensor_hom (X Y : A.C) :
    d.π _ ≫ (d.redTensor X Y).hom = d.π X ⊗ₘ d.π Y := by
  simp [redTensor, tensorHom_def]

@[reassoc (attr := simp)]
lemma tensorHom_π_redTensor_inv (X Y : A.C) :
    (d.π X ⊗ₘ d.π Y) ≫ (d.redTensor X Y).inv = d.π _ := by
  rw [← π_redTensor_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {W X' Y' X'' Y'' : A.C}

@[reassoc]
lemma redTensor_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    d.redMap (f ⊗ₘ g) ≫ (d.redTensor ..).hom =
      (d.redTensor ..).hom ≫ (d.redMap f ⊗ₘ d.redMap g) := by
  rw [← cancel_epi (d.π _)]
  simp

@[reassoc]
lemma redRight_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    d.redMap (f ⊗ₘ g) ≫ (d.redRight ..).hom =
      (d.redRight ..).hom ≫ (f ⊗ₘ d.redMap g) := by
  rw [← cancel_epi (d.π _)]
  simp [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom]

@[reassoc]
lemma redLeft_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    d.redMap (f ⊗ₘ g) ≫ (d.redLeft ..).hom =
      (d.redLeft ..).hom ≫ (d.redMap f ⊗ₘ g) := by
  rw [← cancel_epi (d.π _)]
  simp [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom]

/-- Tensor product of local arrows. -/
def redTensorMap (f : d.red X ⟶ d.red X') (g : d.red Y ⟶ d.red Y') :
    d.red (X ⊗ Y) ⟶ d.red (X' ⊗ Y') :=
  (d.redTensor ..).hom ≫ (f ⊗ₘ g) ≫ (d.redTensor ..).inv

@[reassoc]
lemma redMap_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    d.redMap (f ⊗ₘ g) = d.redTensorMap (d.redMap f) (d.redMap g) := by
  simp [redTensorMap, ← redTensor_naturality_assoc]

@[reassoc (attr := simp)]
lemma redTensorMap_comp (f : d.red X ⟶ d.red X') (g : d.red Y ⟶ d.red Y')
    (f' : d.red X' ⟶ d.red X'') (g' : d.red Y' ⟶ d.red Y'') :
    d.redTensorMap f g ≫ d.redTensorMap f' g' = d.redTensorMap (f ≫ f') (g ≫ g') := by
  simp [redTensorMap]

@[simp]
lemma redTensorMap_zero_left (g : d.red Y ⟶ d.red Y') :
    d.redTensorMap (0 : d.red X ⟶ d.red X') g = 0 := by
  simp [redTensorMap, tensorHom_def]

@[simp]
lemma redTensorMap_zero_right (f : d.red X ⟶ d.red X') :
    d.redTensorMap f (0 : d.red Y ⟶ d.red Y') = 0 := by
  simp [redTensorMap, tensorHom_def]

@[reassoc]
lemma redTensorMap_id_right (f : d.red X ⟶ d.red X') (Y : A.C) :
    d.redTensorMap f (𝟙 (d.red Y)) ≫ (d.redLeft ..).hom =
      (d.redLeft ..).hom ≫ (f ▷ Y) := by
  rw [← cancel_mono (d.red X' ◁ d.π Y)]
  simp [redTensorMap, redTensor]
  exact (tensorHom_def' f (d.π Y)).symm.trans (tensorHom_def ..)

/-- Integral tensor block when denominator depths cancel. -/
def cancelPair (f : X ⟶ Y ⊗ d.obj) (g : Z ⊗ d.obj ⟶ W) :
    X ⊗ Z ⟶ Y ⊗ W :=
  (f ▷ Z) ≫ (α_ _ _ _).hom ≫ (Y ◁ ((β_ _ _).hom ≫ g))

lemma cancelPair_tr (f : X ⟶ Y ⊗ d.obj) (Z : A.C) :
    d.cancelPair f (d.tr Z) = (f ≫ d.tr Y) ▷ Z := by
  unfold cancelPair tr
  rw [← BraidedCategory.braiding_naturality_left_assoc]
  simp

lemma redMap_whiskerLeft (X : A.C) (g : Y ⟶ Y') :
    d.redMap (X ◁ g) =
      d.redTensorMap (𝟙 _) (d.redMap g) := by
  simpa using d.redMap_tensorHom (𝟙 X) g

lemma redMap_whiskerRight (f : X ⟶ X') (Y : A.C) :
    d.redMap (f ▷ Y) =
      d.redTensorMap (d.redMap f) (𝟙 _) := by
  simpa using d.redMap_tensorHom f (𝟙 Y)

/-- Reducing a tensor block with canceled denominators. -/
lemma redMap_cancelPair {d e : Depth A}
    (f : X ⟶ Y ⊗ d.obj) (g : Z ⊗ d.obj ⟶ W) (u : e.red Z ⟶ e.red W)
    (h : e.redMap g = e.redMap (d.tr Z) ≫ u) :
    e.redMap (d.cancelPair f g) = e.redTensorMap (e.redMap (f ≫ d.tr Y)) u := by
  calc
    _ = e.redMap (d.cancelPair f (d.tr Z)) ≫ e.redTensorMap (𝟙 _) u := by
      simp [cancelPair, redMap_whiskerLeft, h]
    _ = _ := by rw [cancelPair_tr, redMap_whiskerRight, redTensorMap_comp]; simp

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
