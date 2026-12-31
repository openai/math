module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-! Lemmas for predictions, via support inclusions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid

open Set

variable {ι S L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
    {P : Pavement ι S L} {w : ℝ} (R : P.Valid w) {b c : Block}

include R

theorem simplex_high (hb : b.Good w) (hc : c.Good w)
    (hle : b ≤ c) {s t : ι → S} {r q : ι → ℝ} (hq : 0 ≤ q)
    (heq : ∀ i, q i = 0 ∨ s i = t i)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : b.h ≤ ε * c.h) (hqr : ∀ i, q i ≤ ε * r i) :
    (P.simplex b s r).gt 0 ≤ (P.simplex c t q).ge (1-ε) := by
  classical
  refine P.simplex_gt_le le_rfl fun u hub y hy h => ?_
  have huc : u ∈ Icc 0 c.h := ⟨hub.1, hub.2.trans hle.2⟩
  let z i := if q i = 0 then 1 else y i
  have hz : z ∈ Icc 0 1 :=
    ⟨fun i => by dsimp [z]; split; norm_num; exact hy.1 i,
      fun i => by dsimp [z]; split; exact le_rfl; exact hy.2 i⟩
  have hb' := hb.weak.age hub
  have hc' := hc.weak.age huc
  have h' : b.age u ≤ c.age u := ⟨hle.1, le_rfl⟩
  have hr := (P.tile_le_rect (b.age u) s y).trans (R.mono hb' hc' h')
  have htile : P.tile (b.age u) s y ≤ P.tile (c.age u) t z := by
    refine le_inf hr (le_iInf fun i => ?_)
    dsimp [z]
    split_ifs with h0
    · rw [R.jet_one hc']
      exact hr
    rw [← (heq i).resolve_left h0]
    exact (inf_le_right.trans (iInf_le _ i)).trans
      (R.jet_mono hb' hc' h' i _ (hy.1 i) le_rfl (hy.2 i))
  refine (htile.trans (P.tile_le_simplex hq t huc hz)).trans (Score.ge_antitone _ ?_)
  have huv : u / c.h ≤ ε * (u / b.h) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hc.h_pos hb.h_pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu hub.1]
  have hyz : ∑ i, q i * z i ≤ ε * ∑ i, r i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    convert mul_le_mul_of_nonneg_right (hqr i) (hy.1 i) using 1
    by_cases hi : q i = 0 <;> simp [hi, z]
  unfold affine at *
  nlinarith only [huv, hyz, mul_nonneg hε h.le]

theorem simplex_narrow (hb : b.Good w) (hc : c.Good w) (hle : b ≤ c)
    {r : ι → ℝ} (hr : 0 ≤ r) (s : ι → S) (i : ι)
    {a : ℝ} (ha : a ≤ 1) (ha' : 1 ≤ r i * a) :
    (P.simplex b s r).gt 0 ≤ P.jet c i (s i) a := by
  refine P.simplex_gt_le le_rfl fun u hub y hy h => ?_
  have hri : r i * y i < r i * a := calc
    _ ≤ ∑ j, r j * y j := Finset.single_le_sum (f := fun j => r j * y j)
        (fun j _ => mul_nonneg (hr j) (hy.1 j)) (Finset.mem_univ _)
    _ < 1 := by
        unfold affine at h
        linarith [div_nonneg hub.1 hb.h_pos.le]
    _ ≤ _ := ha'
  have hi : y i ≤ a :=
    not_lt.mp fun hh => hri.not_ge (mul_le_mul_of_nonneg_left hh.le (hr i))
  exact (inf_le_right.trans (iInf_le _ i)).trans (R.jet_mono (hb.weak.age hub) hc.weak
    ((Block.age_le hub.2).trans hle) i _ (hy.1 i) hi ha)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid
