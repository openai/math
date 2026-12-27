module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

attribute [local irreducible] Adic.Hat Frac.functor

namespace QForm

omit [P.Saturated] in
lemma finite_arch (X : QForm P) : FiniteBan X.arch := X.model.isForm.tgt

lemma dim_zero {X : QForm P} (h : IsZero X) : dim X.arch = 0 :=
  X.finite_arch.dim_eq_zero_iff.mpr ((archFunctor P).map_isZero h)
omit [P.Saturated] in
lemma dim_arch_nonneg (X : QForm P) : 0 ≤ dim X.arch := dim_nonneg _
lemma dim_iso {X Y : QForm P} (e : X ≅ Y) : dim X.arch = dim Y.arch :=
  X.finite_arch.dim_iso Y.finite_arch (archIso e)
lemma dim_exact {S : ShortComplex (QForm P)} (h : S.ShortExact) :
    dim S.X₂.arch = dim S.X₁.arch + dim S.X₃.arch :=
  S.X₁.finite_arch.dim_ses S.X₂.finite_arch S.X₃.finite_arch (h.ses.map (archFunctor P))

def rank : Len (QForm P) ℝ where
  toFun X := dim X.arch
  zero' := dim_zero
  nonneg' := dim_arch_nonneg
  iso' := dim_iso
  exact' := dim_exact

def entropy : Len (QForm P) ℝ≥0∞ where
  toFun X := X.generic.entropy
  zero' {X} h := entropy_eq_zero.mpr (X.isZero_iff.mp h)
  nonneg' _ := bot_le
  iso' e := entropy_iso (genericIso e)
  exact' h := entropy_exact (h.map_of_exact (genericFunctor P))

variable (X : QForm P) (v : Place ℚ)

theorem rank_apply : rank X = dim X.arch := rfl
theorem entropy_apply : entropy X = X.generic.entropy := rfl

theorem entropy_faithful : (entropy (P := P)).Faithful :=
  fun _ h => (isZero_iff _).mpr (entropy_eq_zero.mp h)

theorem entropy_eq_zero : entropy X = 0 ↔ IsZero X :=
  entropy.len_eq_zero entropy_faithful

theorem rank_eq_zero : rank X = 0 ↔ IsZero X.arch :=
  X.finite_arch.dim_eq_zero_iff

theorem rank_eq_zero_realize : rank X = 0 ↔ IsZero (X.realize v) :=
  X.rank_eq_zero.trans (X.isZero_realize_iff v).symm

theorem finite_model_iff : LCFinite X.model.src ↔ rank X = 0 :=
  (X.model.finite_src_iff).trans X.rank_eq_zero.symm

theorem finite_generic_iff : LCFinite X.generic ↔ rank X = 0 := by
  refine ⟨fun h => ?_, fun h => (X.finite_model_iff.mpr h).frac none⟩
  apply X.rank_eq_zero.mpr
  have finiteLat : LCFinite X.lat.generic :=
    ne_top_of_le_ne_top h (elen_le_of_epi (genericMap X.πLat))
  have : Mono (Frac.ι none X.lat.disc) := mono_of_mono_fac X.lat.ι_toArch
  exact X.lat.isForm.finite_src_iff.mp
    (ne_top_of_le_ne_top finiteLat (elen_le_of_mono (Frac.ι none X.lat.disc)))

theorem entropy_ne_top : entropy X ≠ ⊤ ↔ rank X = 0 :=
  X.finite_generic_iff

variable {X} {Y : QForm P} (f : X ⟶ Y)

theorem rk_eq_dim : rank.rk f = dim (image (archMap f)) := by
  have := strongEpi_of_epi (archMap (factorThruImage f))
  let e : (image f).arch ≅ image (archMap f) :=
    image.isoStrongEpiMono (archMap (factorThruImage f)) (archMap (image.ι f))
      (by rw [← archMap_comp,image.fac])
  rw [Len.rk_eq_len_image,rank_apply]
  exact (image f).finite_arch.dim_iso (X.finite_arch.finite_image Y.finite_arch _) e

theorem entropy_rk : entropy.rk f = erk (genericMap f) := by
  have := strongEpi_of_epi (genericMap (factorThruImage f))
  let e : (image f).generic ≅ image (genericMap f) :=
    image.isoStrongEpiMono (genericMap (factorThruImage f)) (genericMap (image.ι f))
      (by rw [← genericMap_comp,image.fac])
  rw [Len.rk_eq_len_image,entropy_apply,erk_eq_elen_image]
  exact entropy_iso e

theorem rk_eq_zero_realize : rank.rk f = 0 ↔ realizeMap v f = 0 := by
  rw [Len.rk_eq_len_image,rank_eq_zero_realize (image f) v]
  refine ⟨fun h => ?_, fun h => (IsZero.iff_id_eq_zero _).mpr ?_⟩
  · rw [← image.fac f,realizeMap_comp,h.eq_of_src (realizeMap _ (image.ι f)) 0,comp_zero]
  · rw [← cancel_mono (realizeMap v (image.ι f)),Category.id_comp,zero_comp,
      ← cancel_epi (realizeMap v (factorThruImage f)),← realizeMap_comp,image.fac,comp_zero,h]

theorem rk_eq_zero_arch : rank.rk f = 0 ↔ archMap f = 0 :=
  rk_eq_zero_realize (.infinite default) f

theorem rk_finite : entropy.rk f ≠ ⊤ ↔ rank.rk f = 0 := by
  rw [Len.rk_eq_len_image,Len.rk_eq_len_image,entropy_ne_top]

private lemma exists_split (hY : rank Y = 0) :
    ∃ i : Y.generic ⟶ Y.model.src, i ≫ Frac.ι none _ = 𝟙 _ := by
  have := (Y.finite_model_iff.mpr hY).splitting
  let e := asIso (biprod.lift (Frac.ι none Y.model.src)
    (Pi.lift (fun p : Nat.Primes => Adic.ι p.val Y.model.src)))
  have k : Frac.ι none Y.model.src = e.hom ≫ biprod.fst := (biprod.lift_fst ..).symm
  exact ⟨biprod.inl ≫ e.inv, by rw [k,Category.assoc,Iso.inv_hom_id_assoc,biprod.inl_fst]⟩

theorem exists_integral_of_rank_zero (hY : rank Y = 0) (a : X.generic ⟶ Y.generic) :
    ∃ g : X.model ⟶ Y.model, genericMap (Form.homQ g) = a := by
  obtain ⟨i,hi⟩ := exists_split hY
  refine ⟨Form.homMk (Frac.ι none _ ≫ a ≫ i) 0
    ((Y.rank_eq_zero.mp hY).eq_of_tgt ..),?_⟩
  rw [genericMap_homQ]
  apply Frac.hom_ext Y.local_generic
  rw [Frac.ι_map,Form.srcMap_homMk,Category.assoc,Category.assoc,hi,Category.comp_id]

theorem genericMap_surjective (hY : rank Y = 0) :
    Function.Surjective (genericMap (X := X) (Y := Y)) := by
  intro a
  obtain ⟨g,h⟩ := exists_integral_of_rank_zero hY a
  exact ⟨Form.homQ g,h⟩

theorem exists_rank_zero (V : P.RAb) (fin : LCFinite V) (loc : Frac.IsLocal none V) :
    ∃ X : QForm P, rank X = 0 ∧ Nonempty (X.generic ≅ V) := by
  have := loc.isIso_ι
  exact ⟨fin.form.toQ, fin.form.toQ.finite_model_iff.mp fin, ⟨(asIso (Frac.ι none V)).symm⟩⟩

variable (P)

/-- Rank-zero objects. -/
def rankZero : ObjectProperty (QForm P) := fun Z => rank Z = 0

/-- Uniquely divisible finite groups. -/
def finiteLocal : ObjectProperty P.RAb := fun V => LCFinite V ∧ Frac.IsLocal none V

def restrictGeneric : (rankZero P).FullSubcategory ⥤ (finiteLocal P).FullSubcategory :=
  (finiteLocal P).lift ((rankZero P).ι ⋙ genericFunctor P)
    fun Z => ⟨Z.obj.finite_generic_iff.mpr Z.property, Z.obj.local_generic⟩

instance : (restrictGeneric P).Faithful := by unfold restrictGeneric; infer_instance

instance : (restrictGeneric P).Full where
  map_surjective {A B} a := by
    obtain ⟨g,hg⟩ := genericMap_surjective B.property a.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

instance : (restrictGeneric P).EssSurj where
  mem_essImage V := by
    obtain ⟨A,hA,⟨e⟩⟩ := exists_rank_zero V.obj V.property.1 V.property.2
    exact ⟨⟨A,hA⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

instance : (restrictGeneric P).IsEquivalence where

variable {P}

theorem mono_realizeMap_iff_rank_zero :
    Mono (realizeMap v f) ↔ rank (kernel f) = 0 := by
  rw [rank_eq_zero_realize _ v]
  change Mono ((realizeFunctor P v).map f) ↔ _
  rw [((ExactPair.kernel f).map _).mono_iff]
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).mpr ?_, fun h => h.eq_of_src ..⟩
  rw [← cancel_mono ((realizeFunctor P v).map (kernel.ι f)),Category.id_comp,zero_comp,h]

theorem epi_realizeMap_iff_rank_zero :
    Epi (realizeMap v f) ↔ rank (cokernel f) = 0 := by
  rw [rank_eq_zero_realize _ v]
  change Epi ((realizeFunctor P v).map f) ↔ _
  rw [((ExactPair.cokernel f).map _).epi_iff]
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).mpr ?_, fun h => h.eq_of_tgt ..⟩
  erw [← cancel_epi ((realizeFunctor P v).map (cokernel.π f)),Category.comp_id,comp_zero,h]

theorem rk_eq_source_iff :
    rank.rk f = rank X ↔ Mono (realizeMap v f) := by
  rw [← rank.len_kernel_add_rk f, mono_realizeMap_iff_rank_zero,eq_comm,add_eq_right]

theorem rk_eq_target_iff :
    rank.rk f = rank Y ↔ Epi (realizeMap v f) := by
  rw [← rank.rk_add_len_cokernel f, epi_realizeMap_iff_rank_zero,eq_comm,add_eq_left]

end QForm

namespace Lat

@[simp] theorem rank_toQ (X : Lat P) :
    QForm.rank X.toQ = X.arch.dim := rfl

variable {X Y : Lat P}

@[simp] theorem rk_toQ (f : X ⟶ Y) :
    QForm.rank.rk f.toQ = f.rank := by
  rw [QForm.rk_eq_dim,archMap_toQ]
  rfl

theorem rk_eq_source_iff {Z : QForm P} (f : X.toQ ⟶ Z) :
    QForm.rank.rk f = X.arch.dim ↔ Mono f := by
  rw [← rank_toQ,QForm.rk_eq_source_iff (.infinite default)]
  exact ⟨fun _ => QForm.mono_of_mono_realize (.infinite default) f, fun _ => inferInstance⟩

theorem rk_eq_zero {Z : QForm P} (f : Z ⟶ X.toQ) :
    QForm.rank.rk f = 0 ↔ f = 0 := by
  rw [QForm.rk_eq_zero_realize (.infinite default), ← QForm.realizeMap_zero]
  exact ⟨fun h => QForm.realizeMap_injective _ h, congrArg _⟩

theorem entropy_ne_top {Z : QForm P} (f : Z ⟶ X.toQ) :
    QForm.entropy.rk f ≠ ⊤ ↔ f = 0 := by
  rw [QForm.rk_finite, rk_eq_zero]

end Lat

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
