module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Single
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.IsRamp.RampLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Static checks for vertical fares -/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open Probability.Langlands

open Search Filter

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
    {F : GField} {m : o.Axes} {W : o.Width}
    (h : (M.reed F m W).Valid (m.r F) W.w)
    (p : Nat.Primes)
include h

local notation "x" => M.tone F m W p

public lemma tone_range : (x).InRange 0 1 := by
  simpa [tone,max_eq_left h.w_pos.le,h.w_pos.ne'] using
    (h.weight_range p W.w).scale (inv_pos.mpr h.w_pos).le

private lemma tone_top {t} (ht : t ≤ 0) : (x).ge t = ⊤ :=
  top_unique (by simpa [ht] using (tone_range h p).1 t)

private lemma tone_ge {t} (ht : 0 < t) : (x).ge t =
    M.index F m W (Finsupp.single p (max (W.w - t * W.w) 0)) := by
  rw [tone,Score.ge_scale _ (inv_pos.mpr h.w_pos),div_inv_eq_mul,
    h.ge_weight p _ (mul_pos ht h.w_pos)]

public lemma tone_d (t) : M.d _ ((x).ge t) = 0 := by
  rcases le_or_gt t 0 with ht|ht
  · rw [tone_top h p ht]; exact (M.flat 0).d_top _
  · rw [tone_ge h p ht,M.d_index]

public lemma tone_clear (t) : M.d _ ((x).gt t) ≠ ⊥ := by
  suffices M.d _ ((x).gt t) = 0 by rw [this]; simp
  rcases lt_or_ge t 0 with ht|ht
  · rw [Score.gt_neg_full (tone_range h p).1 ht]; exact (M.flat 0).d_top _
  · rw [tone, Score.gt_scale _ (inv_pos.mpr h.w_pos), div_inv_eq_mul,
      h.gt_weight p _ (mul_nonneg ht h.w_pos.le)]
    exact M.d_index

public lemma tone_complement (t) : IsComplemented ((x).ge t) := by
  rcases le_or_gt t 0 with ht|ht
  · rw [tone_top h p ht]; exact ⟨_,isCompl_top_bot⟩
  obtain ⟨q,hq⟩ := exists_ne p
  let a := max (W.w - t * W.w) 0
  have a0 : 0 ≤ a := le_max_right ..
  have aw : a ≤ W.w := max_le (sub_le_self _ (mul_pos ht h.w_pos).le) h.w_pos.le
  let i := Finsupp.single p a
  let j := Finsupp.single q (W.w - a)
  have hi : 0 ≤ i := Finsupp.single_nonneg.mpr a0
  have hj : 0 ≤ j := Finsupp.single_nonneg.mpr (sub_nonneg.mpr aw)
  have s : i ⊔ j = i + j := by
    ext k
    rcases eq_or_ne p k with rfl|hne
    · simp [i,j,hq,max_eq_left a0]
    · simpa [i,hne] using hj k
  let f := M.index F m W
  rw [tone_ge h p ht]
  change IsComplemented (f i)
  have di : i.degree = a := Finsupp.degree_single ..
  have dj : j.degree = W.w - a := Finsupp.degree_single ..
  have m1 : f i ⊔ f j = ⊤ := by
    unfold f
    rw [← M.index_sup hi hj,s]
    refine eq_of_le_of_rk_ge le_top ?_
    rw [M.index_rank (add_nonneg hi hj),map_add,di,dj,add_sub_cancel, min_self,M.mass]
  refine ⟨f j, disjoint_iff.mpr ?_, codisjoint_iff.mpr m1⟩
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot, ← add_le_add_iff_left (rk (f i ⊔ f j)), rk_sup_add_rk_inf,m1,M.mass]
  unfold f
  rw [M.index_rank hi,M.index_rank hj,di,dj,min_eq_right aw,min_eq_right (sub_le_self _ a0),
    ← mul_add,add_sub_cancel,add_zero]

public lemma tone_call {t} (ht : 0 ≤ t) :
    callPayoff (x).law t = den (M.Slab F m W) * max (1-t) 0 ^ 2 / 2 := by
  have r := tone_range h p
  rcases lt_or_ge 1 t with gt|le
  · rw [Score.callPayoff_high r.l2.l1 (r.2.trans (Score.constant_mono gt.le)),
      max_eq_right (sub_nonpos.mpr gt.le)]
    ring
  let z := fun u => (x).ge (1-u)
  have s : IsRamp z (den (M.Slab F m W)) := by
    refine ⟨fun _ _ _ _ he => (x).ge_antitone (sub_le_sub_left he _), ?_⟩
    rintro u ⟨hu,hu'⟩
    unfold z den
    rcases hu'.eq_or_lt with rfl|lt
    · rw [tone_top h p (by linarith),mul_one]
    rw [tone_ge h p (by linarith),M.index_rank (Finsupp.single_nonneg.mpr (le_max_right ..)),
      Finsupp.degree_single,M.mass,show W.w - (1-u)*W.w = W.w*u by ring,
      max_eq_left (mul_nonneg h.w_pos.le hu),
      min_eq_right (mul_le_of_le_one_right h.w_pos.le hu'),mul_assoc]
  have e : Score.ramp z = (x) := by
    refine Score.ext (funext fun u => ?_)
    have r' := Score.ramp_range z
    rcases le_or_gt u 0 with h0|h0
    · rw [tone_top h p h0]
      exact top_unique (by simpa [h0] using r'.1 u)
    rcases le_or_gt u 1 with h1|h1
    · simpa [z] using s.ge (t := 1-u) ⟨by linarith,by linarith⟩
    · exact le_antisymm ((r'.2 u).trans (by simp [h1.not_ge])) ((r.2 u).trans (by simp [h1.not_ge]))
  rw [max_eq_left (sub_nonneg.mpr le),← e]
  exact s.call ⟨ht,le⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
