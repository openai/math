module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.LenFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.Surjective

/-!
# Descending lengths along Serre quotients

This works for arbitrary additive lengths, e.g. extended real lengths.
In particular we can form the quotient by length-zero objects; the length
then becomes faithful.
-/

@[expose] public section

noncomputable section

universe v v' u u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
variable (L : Len C M)

section

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (hs : F.SubobjectSurjective)
variable (h : ∀ X : C, IsZero (F.obj X) → L X = 0)
variable {X Y : C}

include h in
lemma len_of_isIso_map (f : X ⟶ Y) [IsIso (F.map f)] : L X = L Y := by
  have hk : L (kernel f) = 0 := h _ <|
    ((Preadditive.mono_iff_isZero_kernel _).mp (inferInstance : Mono (F.map f))).of_iso
      (PreservesKernel.iso F f)
  have hc : L (cokernel f) = 0 := h _ <|
    ((Preadditive.epi_iff_isZero_cokernel _).mp (inferInstance : Epi (F.map f))).of_iso
      (PreservesCokernel.iso F f)
  rw [← L.len_kernel_add_rk f, ← L.rk_add_len_cokernel f, hk, hc, zero_add, add_zero]

include hs h in
lemma len_of_iso_obj (e : F.obj X ≅ F.obj Y) : L X = L Y := by
  obtain ⟨_, s, g, hs, hg⟩ := hs.exists_roof e.hom
  have : IsIso (F.map g) := by rw [← hg]; infer_instance
  exact (L.len_of_isIso_map F h s).symm.trans (L.len_of_isIso_map F h g)

/-- Descent of length with specified lifts of objects. -/
def descendWith (i : D → C) (e : ∀ X, F.obj (i X) ≅ X) : Len D M where
  toFun X := L (i X)
  zero' hz := h _ (hz.of_iso (e _))
  nonneg' _ := L.len_nonneg _
  iso' p := L.len_of_iso_obj F hs h (e _ ≪≫ p ≪≫ (e _).symm)
  exact' {S} hS := by
    obtain ⟨T, a, c, _⟩ := hs.exists_subobject_shortExact hS (e S.X₂)
    exact (L.len_add_len_cokernel T.arrow).symm.trans
      (congrArg₂ (· + ·) (L.len_of_iso_obj F hs h (a ≪≫ (e _).symm))
        (L.len_of_iso_obj F hs h (c ≪≫ (e _).symm)))

lemma descendWith_obj (i : D → C) (e : ∀ X, F.obj (i X) ≅ X) (X : C) :
    L.descendWith F hs h i e (F.obj X) = L X :=
  L.len_of_iso_obj F hs h (e _)

lemma descendWith_faithful (i : D → C) (e : ∀ X, F.obj (i X) ≅ X)
    (hf : ∀ X, L X = 0 → IsZero (F.obj X)) : (L.descendWith F hs h i e).Faithful :=
  fun X hX => (hf (i X) hX).of_iso (e X).symm

variable [F.EssSurj]

/-- Descent of length. -/
def descend : Len D M := L.descendWith F hs h _ F.objObjPreimageIso

@[simp] lemma descend_obj (X : C) : L.descend F hs h (F.obj X) = L X :=
  L.descendWith_obj ..

lemma descend_faithful (hf : ∀ X, L X = 0 → IsZero (F.obj X)) :
    (L.descend F hs h).Faithful :=
  L.descendWith_faithful _ _ _ _ _ hf

@[simp] lemma precomp_descend : (L.descend F hs h).precomp F = L :=
  Len.ext (L.descend_obj F hs h)

@[simp] lemma descend_rk (f : X ⟶ Y) : (L.descend F hs h).rk (F.map f) = L.rk f := by
  rw [rk_map_eq_precomp, precomp_descend]

@[simp] lemma descend_size (S : Subobject X) :
    (L.descend F hs h).size (S.fmap F) = L.size S := by
  rw [size_fmap_eq_precomp, precomp_descend]

@[simp] lemma descend_defect (S T : Subobject X) :
    (L.descend F hs h).defect (S.fmap F) (T.fmap F) = L.defect S T := by
  rw [defect_fmap_eq_precomp, precomp_descend]

lemma precomp_injective : Function.Injective (fun L : Len D M => L.precomp F) := by
  intro L₁ L₂ h
  ext X
  rw [← L₁.len_iso (F.objObjPreimageIso X), ← L₂.len_iso (F.objObjPreimageIso X)]
  exact congrArg (fun L : Len C M => L (F.objPreimage X)) h

end

section

variable (P : ObjectProperty C) [P.IsSerreClass]
variable (h : ∀ X : C, P X → L X = 0)
local notation "Q" => P.isoModSerre.Q
open ObjectProperty.SerreClassLocalization

/-- Descent to the Serre quotient, with definitional equality of lengths. -/
def quotient : Len P.isoModSerre.Localization M :=
  L.descendWith Q (Serre.subobjectSurjective P)
    (fun X hx => h X ((isZero_obj_iff Q P X).mp hx))
    (Localization.Construction.objEquiv P.isoModSerre).symm
    (fun _ => Iso.refl _)

@[simp] lemma quotient_obj (X : C) : L.quotient P h ((Q).obj X) = L X := rfl

@[simp] lemma precomp_quotient : (L.quotient P h).precomp Q = L :=
  Len.ext fun _ => rfl

variable {X Y : C}

@[simp] lemma quotient_rk (f : X ⟶ Y) : (L.quotient P h).rk ((Q).map f) = L.rk f := by
  rw [rk_map_eq_precomp, precomp_quotient]

@[simp] lemma quotient_size (S : Subobject X) :
    (L.quotient P h).size (S.fmap Q) = L.size S := by
  rw [size_fmap_eq_precomp, precomp_quotient]

@[simp] lemma quotient_defect (S T : Subobject X) :
    (L.quotient P h).defect (S.fmap Q) (T.fmap Q) = L.defect S T := by
  rw [defect_fmap_eq_precomp, precomp_quotient]

lemma quotient_faithful (hf : ∀ X, L X = 0 → P X) : (L.quotient P h).Faithful :=
  L.descendWith_faithful _ _ _ _ _ fun X hx => (isZero_obj_iff Q P X).mpr (hf X hx)

end

/-- Serre class of negligible objects. -/
def null : ObjectProperty C := fun X => L X = 0

lemma null_iff (X : C) : L.null X ↔ L X = 0 := Iff.rfl

variable [IsOrderedAddMonoid M]

open scoped ZeroObject in
instance : L.null.IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, L.len_zero⟩
  prop_of_mono f _ h := ((L.len_le_of_mono f).trans_eq h).antisymm (L.len_nonneg _)
  prop_of_epi f _ h := ((L.len_le_of_epi f).trans_eq h).antisymm (L.len_nonneg _)
  prop_X₂_of_shortExact h h₁ h₂ := by
    rw [null_iff] at h₁ h₂ ⊢
    rw [L.len_shortExact h, h₁, h₂, zero_add]

lemma quotient_null_faithful : (L.quotient L.null (fun _ => id)).Faithful :=
  L.quotient_faithful _ _ fun _ => id

variable {X Y : C}

lemma isoModSerre_null_iff (f : X ⟶ Y) :
    L.null.isoModSerre f ↔ L (kernel f) = 0 ∧ L (cokernel f) = 0 := by
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff]
  rfl

lemma quotient_null_map_eq_zero (f : X ⟶ Y) :
    L.null.isoModSerre.Q.map f = 0 ↔ L.rk f = 0 := by
  rw [← rk_eq_zero _ L.quotient_null_faithful, quotient_rk]

lemma quotient_null_fmap_le (S T : Subobject X) :
    S.fmap L.null.isoModSerre.Q ≤ T.fmap L.null.isoModSerre.Q ↔ L.defect S T = 0 := by
  rw [← defect_eq_zero _ L.quotient_null_faithful, quotient_defect]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len
