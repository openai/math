module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exactness on elements
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

lemma exact_iff (s : ShortComplex C) :
    s.Exact ↔ ∀ y, ap s.g y = 0 → ∃ x, ap s.f x = y :=
  (s.exact_map_iff_of_faithful (embedding C)).symm.trans
    (ShortComplex.moduleCat_exact_iff _)

lemma exact_mk_iff (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) :
    (ShortComplex.mk f g w).Exact ↔ ∀ y, ap g y = 0 → ∃ x, ap f x = y :=
  exact_iff _

lemma exact_iff_function_exact (s : ShortComplex C) :
    s.Exact ↔ Function.Exact (ap s.f) (ap s.g) :=
  (s.exact_map_iff_of_faithful (embedding C)).symm.trans
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

@[simp] lemma ap_g_f (s : ShortComplex C) (x : El s.X₁) :
    ap s.g (ap s.f x) = 0 := by
  rw [← ap_comp, s.zero, ap_zero]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ShortComplex.Exact.ex_ap
    {s : ShortComplex C} (h : s.Exact) (y : El s.X₂) (hy : ap s.g y = 0) :
    ∃ x, ap s.f x = y :=
  (exact_iff s).mp h y hy

lemma shortExact_iff (s : ShortComplex C) :
    s.ShortExact ↔ Function.Injective (ap s.f) ∧
      (∀ y, ap s.g y = 0 → ∃ x, ap s.f x = y) ∧ Function.Surjective (ap s.g) := by
  rw [← exact_iff s, ← mono_iff_injective, ← epi_iff_surjective]
  exact ⟨fun h => ⟨h.mono_f, h.exact, h.epi_g⟩, fun ⟨_,h,_⟩ => ⟨h⟩⟩

lemma shortExact_mk_iff (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) :
    (ShortComplex.mk f g w).ShortExact ↔ Function.Injective (ap f) ∧
      (∀ y, ap g y = 0 → ∃ x, ap f x = y) ∧ Function.Surjective (ap g) :=
  shortExact_iff _

lemma kernel_iff (f : X ⟶ Y) (x : El X) :
    ap f x = 0 ↔ ∃ z, ap (kernel.ι f) z = x :=
  (exact_iff_function_exact _).mp (ShortComplex.kernelSequence_exact f) x

lemma cokernel_iff (f : X ⟶ Y) (y : El Y) :
    ap (cokernel.π f) y = 0 ↔ ∃ x, ap f x = y :=
  (exact_iff_function_exact _).mp (ShortComplex.cokernelSequence_exact f) y

@[simp] lemma ap_kernel_ι (f : X ⟶ Y) (z : El (kernel f)) :
    ap f (ap (kernel.ι f) z) = 0 :=
  (kernel_iff f _).mpr ⟨z, rfl⟩

@[simp] lemma ap_cokernel_π (f : X ⟶ Y) (x : El X) :
    ap (cokernel.π f) (ap f x) = 0 :=
  (cokernel_iff f _).mpr ⟨x, rfl⟩

@[simp] lemma ap_kernel_ι_lift (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) (x : El X) :
    ap (kernel.ι g) (ap (kernel.lift g f w) x) = ap f x := by
  rw [← ap_comp, kernel.lift_ι]

@[simp] lemma ap_cokernel_desc_π (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) (y : El Y) :
    ap (cokernel.desc f g w) (ap (cokernel.π f) y) = ap g y := by
  rw [← ap_comp, cokernel.π_desc]

@[simp] lemma ap_image_ι (f : X ⟶ Y) (x : El X) :
    ap (image.ι f) (ap (factorThruImage f) x) = ap f x := by
  rw [← ap_comp, image.fac]

lemma image_iff (f : X ⟶ Y) (y : El Y) :
    (∃ z, ap (image.ι f) z = y) ↔ ∃ x, ap f x = y := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_ap (factorThruImage f) z
    exact ⟨x, (ap_image_ι f x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ap_image_ι f x⟩

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
