module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Integral structure on products of cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

theorem tensor_top_image (S : Subobject X) (Y : A.C) :
    S ⊗ₛ (⊤ : Subobject Y) = imageSubobject (S.arrow ▷ Y) :=
  Subobject.tensor_top S Y

theorem top_tensor_image (X : A.C) (T : Subobject Y) :
    (⊤ : Subobject X) ⊗ₛ T = imageSubobject (X ◁ T.arrow) :=
  Subobject.top_tensor X T

private theorem image_map_arrow (F : A.C ⥤ A.C) [PreservesFiniteColimits F]
    (S : Subobject X) :
    imageSubobject (F.map S.arrow) = kernelSubobject (F.map S.proj) := by
  have h := (ShortComplex.exact_cokernel S.arrow).map_of_epi_of_preservesCokernel F
    (inferInstanceAs (Epi S.proj)) inferInstance
  exact (ShortComplex.exact_iff_image_eq_kernel _).mp h

theorem tensor_top_kernel (S : Subobject X) (Y : A.C) :
    S ⊗ₛ (⊤ : Subobject Y) = kernelSubobject (S.proj ▷ Y) :=
  (tensor_top_image _ _).trans (image_map_arrow (tensorRight Y) S)

theorem top_tensor_kernel (X : A.C) (T : Subobject Y) :
    (⊤ : Subobject X) ⊗ₛ T = kernelSubobject (X ◁ T.proj) :=
  (top_tensor_image _ _).trans (image_map_arrow (tensorLeft X) T)

theorem kernel_tensor_proj (S : Subobject X) (T : Subobject Y) :
    kernelSubobject (S.proj ⊗ₘ T.proj) = S ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ T := by
  rw [tensorHom_def, Subobject.kernel_comp, ← top_tensor_kernel, tensor_top_kernel,
    ← Subobject.pull_push, Subobject.push_tensor_whiskerRight, Subobject.push_top,
    Subobject.image_eq_top_iff.mpr inferInstance]

variable {S : Subobject X} {T : Subobject Y}

theorem Saturated.tensor_top (hs : Saturated S) (Y : A.C) [Bundle Y] :
    Saturated (S ⊗ₛ (⊤ : Subobject Y)) := by
  have := hs.bundle
  rw [tensor_top_kernel]
  exact saturated_kernel _

theorem Saturated.top_tensor (ht : Saturated T) (X : A.C) [Bundle X] :
    Saturated ((⊤ : Subobject X) ⊗ₛ T) := by
  have := ht.bundle
  rw [top_tensor_kernel]
  exact saturated_kernel _

theorem Saturated.sup_tensor (hs : Saturated S) (ht : Saturated T) :
    Saturated (S ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ T) := by
  have := hs.bundle
  have := ht.bundle
  rw [← kernel_tensor_proj]
  exact saturated_kernel _

theorem Saturated.pull_tensor_top (hs : Saturated S) (g : Y ⟶ Z) [Mono g] :
    (S ⊗ₛ ⊤).pull (X ◁ g) = S ⊗ₛ ⊤ := by
  have := hs.bundle
  rw [tensor_top_kernel, ← Subobject.kernel_comp, ← tensorHom_def', tensorHom_def,
      kernelSubobject_comp_mono, tensor_top_kernel]

theorem Saturated.pull_top_tensor (ht : Saturated T) (f : X ⟶ Z) [Mono f] :
    (⊤ ⊗ₛ T).pull (f ▷ Y) = ⊤ ⊗ₛ T := by
  have := ht.bundle
  rw [top_tensor_kernel, ← Subobject.kernel_comp, ← tensorHom_def, tensorHom_def',
      kernelSubobject_comp_mono, top_tensor_kernel]

theorem Saturated.tensor_eq_inf (hs : Saturated S) (T : Subobject Y) :
    S ⊗ₛ T = S ⊗ₛ ⊤ ⊓ ⊤ ⊗ₛ T := by
  rw [top_tensor_image, inf_comm, ← Subobject.push_pull, hs.pull_tensor_top,
    Subobject.push_tensor_whiskerLeft, Subobject.push_arrow_top]

theorem Saturated.tensor_eq_inf' (ht : Saturated T) (S : Subobject X) :
    S ⊗ₛ T = S ⊗ₛ ⊤ ⊓ ⊤ ⊗ₛ T := by
  rw [tensor_top_image, ← Subobject.push_pull, ht.pull_top_tensor,
    Subobject.push_tensor_whiskerRight, Subobject.push_arrow_top]

theorem Saturated.tensor [Bundle X] [Bundle Y] (hs : Saturated S) (ht : Saturated T) :
    Saturated (S ⊗ₛ T) := by
  rw [hs.tensor_eq_inf]
  exact (hs.tensor_top _).inf (ht.top_tensor _)

theorem subdeg_tensor_top (S : Subobject X) (Y : A.C) [Bundle Y] :
    subdeg (S ⊗ₛ (⊤ : Subobject Y)) = mass (S : A.C) * deg Y + subdeg S * mass Y := by
  rw [tensor_top_image, imageSubobject_mono, subdeg_mk]
  exact deg_tensor_right _ _

theorem subdeg_top_tensor (X : A.C) [Bundle X] (T : Subobject Y) :
    subdeg ((⊤ : Subobject X) ⊗ₛ T) = mass X * subdeg T + deg X * mass (T : A.C) := by
  rw [top_tensor_image, imageSubobject_mono, subdeg_mk]
  exact deg_tensor _ _

theorem subdeg_tensor [Bundle X] [Bundle Y] (S : Subobject X) (T : Subobject Y) :
    subdeg (S ⊗ₛ T) = mass (S : A.C) * subdeg T + subdeg S * mass (T : A.C) := by
  rw [Subobject.tensor_def, imageSubobject_mono, subdeg_mk]
  exact deg_tensor _ _

variable {U : Cut X} {V : Cut Y}

theorem Rational.sat_tensor_top (hu : Rational U) (Y : A.C) [Bundle Y] :
    sat (U ⊗ₖ (⊤ : Cut Y)) = sat U ⊗ₛ ⊤ :=
  (hu.saturated.tensor_top _).sat_eq (by rw [liftCut_tensor, hu.liftCut_sat, liftCut_top])

theorem Rational.sat_top_tensor (hv : Rational V) (X : A.C) [Bundle X] :
    sat ((⊤ : Cut X) ⊗ₖ V) = ⊤ ⊗ₛ sat V :=
  (hv.saturated.top_tensor _).sat_eq (by rw [liftCut_tensor, hv.liftCut_sat, liftCut_top])

theorem Rational.sat_sup_tensor (hu : Rational U) (hv : Rational V) :
    sat (U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V) = sat U ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ sat V :=
  (hu.saturated.sup_tensor hv.saturated).sat_eq (by
    rw [liftCut_sup, liftCut_tensor, liftCut_tensor, hu.liftCut_sat, hv.liftCut_sat,
      liftCut_top, liftCut_top])

theorem Rational.sat_tensor [Bundle X] [Bundle Y] (hu : Rational U) (hv : Rational V) :
    sat (U ⊗ₖ V) = sat U ⊗ₛ sat V :=
  (hu.saturated.tensor hv.saturated).sat_eq
    (by rw [liftCut_tensor, hu.liftCut_sat, hv.liftCut_sat])

theorem Rational.cutDeg_tensor_top (hu : Rational U) (Y : A.C) [Bundle Y] :
    cutDeg (U ⊗ₖ (⊤ : Cut Y)) = size U * deg Y + cutDeg U * mass Y := by
  rw [← subdeg_sat, hu.sat_tensor_top, subdeg_tensor_top, hu.mass_sat, subdeg_sat]

theorem Rational.cutDeg_top_tensor (hv : Rational V) (X : A.C) [Bundle X] :
    cutDeg ((⊤ : Cut X) ⊗ₖ V) = mass X * cutDeg V + deg X * size V := by
  rw [← subdeg_sat, hv.sat_top_tensor, subdeg_top_tensor, hv.mass_sat, subdeg_sat]

theorem Rational.cutDeg_tensor [Bundle X] [Bundle Y] (hu : Rational U) (hv : Rational V) :
    cutDeg (U ⊗ₖ V) = size U * cutDeg V + cutDeg U * size V := by
  rw [← subdeg_sat, hu.sat_tensor hv, subdeg_tensor, hu.mass_sat, hv.mass_sat,
    subdeg_sat, subdeg_sat]

theorem Rational.cutDeg_sup_tensor [Bundle X] [Bundle Y] (hu : Rational U)
    (hv : Rational V) :
    cutDeg (U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V) =
      cutDeg (U ⊗ₖ (⊤ : Cut Y)) + cutDeg ((⊤ : Cut X) ⊗ₖ V) - cutDeg (U ⊗ₖ V) := by
  simp only [← subdeg_sat]
  rw [hu.sat_sup_tensor hv, hu.sat_tensor_top, hv.sat_top_tensor, hu.sat_tensor hv,
    hu.saturated.tensor_eq_inf (sat V)]
  exact eq_sub_of_add_eq (subdeg_modular _ _)

theorem Clear.tensor [Bundle X] [Bundle Y] (hu : Clear U) (hv : Clear V) :
    Clear (U ⊗ₖ V) :=
  ⟨hu.rational.tensor hv.rational, by rw [hu.rational.cutDeg_tensor hv.rational,
    hu.cutDeg_zero, hv.cutDeg_zero, mul_zero, zero_mul, add_zero]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
