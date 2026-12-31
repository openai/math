module

public import OAI.NumberTheory.Langlands.BZ.LetterBasic
public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.SegmentMap

/-!
# Additional support and classification consequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

section

variable [SupportTheory K]

lemma UPCusp.support_toIrr (x : UPCusp K) : x.toIrr.support = {x.toLetter} := by
  rw [← x.toLetter.support_toIrr, x.toIrr_toLetter]

namespace Irr

lemma support_nu (x : Irr K) (s : ℂ) :
    (x.nu s).support = x.support.map (fun y => y.twist (.normPow K s)) :=
  x.support_twist _

lemma support_nu_real (x : Irr K) (s : ℝ) :
    (x.nu s).support = x.support.map (fun y => y.shift s) := by
  simp only [support_nu, Letter.twist_normPow_real]

lemma map_support_hermDual (x : Irr K) (hu : x.rep.Unitarizable) :
    x.support.map Letter.hermDual = x.support := by
  rw [← support_hermDual, x.hermDual_eq hu]

lemma support_ofChar (χ : LocalChar K) : (ofChar χ).support = {.ofChar χ} := by
  rw [← Letter.toIrr_ofChar, Letter.support_toIrr]

lemma card_support_le (x : Irr K) : x.support.card ≤ x.rank := by
  rw [← sum_support_rank]
  induction x.support using Multiset.induction with
  | empty => simp
  | cons y m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have := y.pos
    omega

lemma support_one : (1 : Irr K).support = 0 := by
  simpa using (1 : Irr K).card_support_le

lemma support_eq_zero_iff (x : Irr K) : x.support = 0 ↔ x = 1 := by
  constructor
  · intro h
    apply eq_one_of_rank_zero
    rw [← sum_support_rank, h]
    simp
  · rintro rfl
    exact support_one

end Irr

end

section

variable [GenericTheory K]

lemma Letter.generic (x : Letter K) : x.toIrr.Generic := Irr.generic_of_cuspidal x.cuspidal

lemma Irr.ofSupport_singleton (x : Letter K) : ofSupport {x} = x.toIrr := by
  rw [← x.support_toIrr, ofSupport_support x.generic]

lemma Letter.st_toSeg (x : Letter K) : x.toSeg.st = x.toIrr := by
  simp [Seg.st_eq_ofSupport, Irr.ofSupport_singleton]

lemma Irr.ofSupport_zero : ofSupport (K := K) 0 = 1 :=
  (support_eq_zero_iff _).mp (support_ofSupport _)

end

variable [Classification K]

lemma Letter.blocks_toIrr (x : Letter K) : x.toIrr.blocks = {x.toSeg} := by
  rw [← x.st_toSeg, Seg.blocks_st]

lemma UPCusp.blocks_toIrr (x : UPCusp K) : x.toIrr.blocks = {x.toLetter.toSeg} := by
  rw [← x.toLetter.blocks_toIrr, x.toIrr_toLetter]

lemma Letter.tempered_iff (x : Letter K) : x.toIrr.Tempered ↔ x.exp = 0 := by
  simp [Irr.Tempered, blocks_toIrr]

lemma UPCusp.tempered (x : UPCusp K) : x.toIrr.Tempered := by
  rw [← x.toIrr_toLetter, Letter.tempered_iff]
  rfl

lemma Seg.nu_st_real (s : Seg K) (r : ℝ) : s.st.nu r = (s.shift r).st := by
  rw [Irr.nu, twist_st, twist_normPow_real]

namespace Irr

open Langlands

lemma blocks_nu (x : Irr K) (s : ℂ) :
    (x.nu s).blocks = x.blocks.map (fun y => y.twist (.normPow K s)) :=
  x.blocks_twist _

lemma blocks_nu_real (x : Irr K) (s : ℝ) :
    (x.nu s).blocks = x.blocks.map (fun y => y.shift s) := by
  simp only [blocks_nu, Seg.twist_normPow_real]

lemma map_blocks_hermDual (x : Irr K) (hu : x.rep.Unitarizable) :
    x.blocks.map Seg.hermDual = x.blocks := by
  rw [← blocks_hermDual, x.hermDual_eq hu]

lemma blocks_ofChar (χ : LocalChar K) :
    (ofChar χ).blocks = {(Letter.ofChar χ).toSeg} := by
  rw [← Letter.toIrr_ofChar, Letter.blocks_toIrr]

lemma card_blocks_le (x : Irr K) : x.blocks.card ≤ x.rank := by
  rw [← sum_blocks_rank]
  induction x.blocks using Multiset.induction with
  | empty => simp
  | cons s m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have := s.pos
    omega

lemma blocks_one : (1 : Irr K).blocks = 0 := by
  simpa using (1 : Irr K).card_blocks_le

lemma blocks_eq_zero_iff (x : Irr K) : x.blocks = 0 ↔ x = 1 := by
  rw [← blocks_one, blocks_injective.eq_iff]

lemma ofBlocks_zero : ofBlocks (K := K) 0 = 1 :=
  (blocks_eq_zero_iff _).mp (blocks_ofBlocks _)

lemma blocks_eq_singleton_iff (x : Irr K) (s : Seg K) : x.blocks = {s} ↔ x = s.st := by
  rw [← s.blocks_st, blocks_injective.eq_iff]

lemma tempered_one : (1 : Irr K).Tempered := by
  simp [Tempered, blocks_one]

lemma tempered_dual_iff (x : Irr K) : x.dual.Tempered ↔ x.Tempered := by
  simp [Tempered, blocks_dual]

lemma tempered_conjugate_iff (x : Irr K) : x.conjugate.Tempered ↔ x.Tempered := by
  simp [Tempered, blocks_conjugate]

lemma tempered_twist_iff (x : Irr K) {χ : LocalChar K} (hu : χ.IsUnitary) :
    (x.twist χ).Tempered ↔ x.Tempered := by
  simp [Tempered, blocks_twist, (LocalChar.isUnitary_iff χ).mp hu]

lemma tempered_nu_iff (x : Irr K) {s : ℂ} (hs : s.re = 0) :
    (x.nu s).Tempered ↔ x.Tempered := by
  apply tempered_twist_iff
  rw [LocalChar.isUnitary_iff, LocalChar.exponent_normPow]
  exact hs

lemma Tempered.hermDual_eq {x : Irr K} (hx : x.Tempered) : x.hermDual = x := by
  apply blocks_injective
  rw [blocks_hermDual]
  calc
    _ = x.blocks.map id := Multiset.map_congr rfl fun s hs => by
      refine Seg.ext (Letter.ext rfl ?_) rfl
      simp [hx _ hs]
    _ = _ := Multiset.map_id _

lemma Tempered.slope_eq {x : Irr K} (hx : x.Tempered) : x.slope = 0 := by
  have h : x.hermDual.slope = -x.slope := by rw [hermDual, slope_conjugate, slope_dual]
  rw [hx.hermDual_eq] at h
  linarith

lemma Tempered.central_isUnitary {x : Irr K} (hx : x.Tempered) : x.central.IsUnitary :=
  x.central_unitary_iff.mpr hx.slope_eq

lemma cuspidal_iff_blocks {x : Irr K} (hp : 0 < x.rank) :
    Cuspidal x.rep ↔ ∃ y : Letter K, x.blocks = {y.toSeg} := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := x.exists_letter hp h
    exact ⟨y, y.blocks_toIrr⟩
  · rintro ⟨y, h⟩
    rw [blocks_eq_singleton_iff, y.st_toSeg] at h
    rw [h]
    exact y.cuspidal

end Irr

lemma Seg.cuspidal_st_iff (s : Seg K) : Cuspidal s.st.rep ↔ s.ht = 0 := by
  rw [Irr.cuspidal_iff_blocks s.pos, blocks_st]
  simp only [Multiset.singleton_inj]
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro h; exact ⟨s.toLetter, ext rfl h⟩

lemma Seg.st_injective : Function.Injective (st (K := K)) := by
  intro s t h
  simpa [blocks_st] using congrArg Irr.blocks h

namespace Irr

lemma support_eq_singleton_iff (x : Irr K) (y : Letter K) :
    x.support = {y} ↔ x = y.toIrr := by
  rw [← expand_blocks, expand_eq_singleton_iff, blocks_eq_singleton_iff, Letter.st_toSeg]

lemma card_support (x : Irr K) :
    x.support.card = x.blocks.card + (x.blocks.map Seg.ht).sum := by
  rw [← expand_blocks, card_expand]

lemma cuspidal_iff_card_support {x : Irr K} (hp : 0 < x.rank) :
    Cuspidal x.rep ↔ x.support.card = 1 := by
  rw [cuspidal_iff_blocks hp, ← expand_blocks, Multiset.card_eq_one]
  simp only [expand_eq_singleton_iff]

end Irr

end OAI.NumberTheory.Langlands.BZ
