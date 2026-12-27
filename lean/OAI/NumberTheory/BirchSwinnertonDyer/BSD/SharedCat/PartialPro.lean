module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
public import Mathlib.CategoryTheory.ObjectProperty.Extensions

import OAI.NumberTheory.BirchSwinnertonDyer.Constants

/-!
# Partial length on Pro

Push forward a faithful additive length by a fully faithful exact functor with
extension-closed image. Specialize to `Pro.const`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal ZeroObject

universe v u v' u'
noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] (F : C ⥤ D)


namespace PartialLength

variable {A B : C} {X Y : D}

/-- Implementation of `push`. -/
def pushVal [LengthInf C] (X : D) : ℝ≥0∞ := by
  classical
  exact if h : F.essImage X then elen h.witness else ∞

lemma pushVal_eq_top [LengthInf C] (h : ¬ F.essImage X) : pushVal F X = ∞ := by
  simp [pushVal, h]

variable [F.Full] [F.Faithful]


lemma pushVal_iso [LengthInf C] (e : F.obj A ≅ X) : pushVal F X = elen A := by
  have h : F.essImage X := ⟨_, ⟨e⟩⟩
  rw [pushVal, _root_.dite_eq_left h]
  exact (LengthInf.std C).iso' (F.preimageIso (h.getIso ≪≫ e.symm))

variable [Abelian D] [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.essImage.IsClosedUnderExtensions] [LengthInf C]

omit [PreservesFiniteLimits F] in
lemma pushVal_add {S : ShortComplex D} (h : S.ShortExact)
    (h₁ : F.essImage S.X₁) (h₃ : F.essImage S.X₃) :
    pushVal F S.X₂ = pushVal F S.X₁ + pushVal F S.X₃ := by
  obtain ⟨B, ⟨e'⟩⟩ := F.essImage.prop_X₂_of_shortExact h h₁ h₃
  obtain ⟨A, ⟨e⟩⟩ := h₁
  let f := F.preimage (e.hom ≫ S.f ≫ e'.inv)
  have : Mono f := F.mono_of_mono_map (by
    have := h.mono_f
    simp only [f, F.map_preimage]
    infer_instance)
  let g : F.obj (cokernel f) ≅ S.X₃ :=
    PreservesCokernel.iso F f ≪≫
      cokernel.mapIso _ S.f e e' (by simp [f]) ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso h.gIsCokernel
  rw [pushVal_iso F e, pushVal_iso F e', pushVal_iso F g]
  exact (LengthInf.std C).exact' (.mk (ShortComplex.exact_cokernel f))


/-- Push an extended length through a fully faithful exact functor
with extension-closed image. -/
@[expose, instance_reducible]
def push : PartialLength D where
  domain := F.essImage
  domain_iso e := Functor.essImage.ofIso e
  domain_kernel f := by
    rintro ⟨A, ⟨e⟩⟩ ⟨B, ⟨e'⟩⟩
    let g := F.preimage (e.hom ≫ f ≫ e'.inv)
    exact ⟨_, ⟨PreservesKernel.iso F g ≪≫ kernel.mapIso _ f e e' (by simp [g])⟩⟩
  domain_cokernel f := by
    rintro ⟨A, ⟨e⟩⟩ ⟨B, ⟨e'⟩⟩
    let g := F.preimage (e.hom ≫ f ≫ e'.inv)
    exact ⟨_, ⟨PreservesCokernel.iso F g ≪≫ cokernel.mapIso _ f e e' (by simp [g])⟩⟩
  domain_X₂ h := F.essImage.prop_X₂_of_shortExact h
  val := pushVal F
  domain_of_ne_top h := by
    by_contra hx
    exact h (pushVal_eq_top F hx)
  iso' {X Y} e := by
    by_cases h : F.essImage X
    · obtain ⟨A, ⟨i⟩⟩ := h
      rw [pushVal_iso F i, pushVal_iso F (i ≪≫ e)]
    · rw [pushVal_eq_top F h, pushVal_eq_top F]
      exact fun h' => h (h'.ofIso e.symm)
  zero_iff' {X} := by
    constructor
    · intro h
      by_cases h' : F.essImage X
      · obtain ⟨A, ⟨i⟩⟩ := h'
        rw [pushVal_iso F i] at h
        exact (F.map_isZero (LengthInf.faithful h)).of_iso i.symm
      · simp [pushVal_eq_top F h'] at h
    · intro h
      rw [pushVal_iso F ((F.map_isZero (isZero_zero _)).iso h)]
      exact (LengthInf.std C).zero' (isZero_zero _)
  add' := pushVal_add F


end PartialLength

/-- Private-import wrapper for the only use here of extension closure. -/
theorem proExtensionWrapper :
    (Pro.const (C := C)).essImage.IsClosedUnderExtensions := by
  infer_instance

variable [LengthInf C]

instance : PartialLength (Pro C) :=
  letI := proExtensionWrapper (C := C)
  PartialLength.push Pro.const

@[simp] lemma plen_const (X : C) : plen (Pro.const.obj X) = elen X :=
  PartialLength.pushVal_iso Pro.const (Iso.refl _)

lemma admitsLen_iff_const (X : Pro C) :
    AdmitsLen X ↔ Pro.const.essImage X := Iff.rfl

@[simp] lemma admitsLen_const (X : C) :
    AdmitsLen (Pro.const.obj X) := ⟨_, ⟨Iso.refl _⟩⟩

@[simp] lemma finLen_const (X : C) :
    FinLen (Pro.const.obj X) ↔ elen X ≠ ∞ := by simp [FinLen]

@[simp] lemma flen_const (X : C) :
    flen (Pro.const.obj X) = (elen X).toReal := by simp [flen]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
