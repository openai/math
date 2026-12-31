module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Try
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Detection of costs from minimization and search

This implements the transfer comparison of P1 fixed:pairing, using Trial.
The criterion applies to ordinary degrees as well as degrees augmented
by a local charge, so it will yield both cost transfer and bill transfer.

Simplification: Trial gives witnesses on both sides, via a low strike.
No need to first prove equality of traces of the two slopes. Nor do we need
any relaxation apparatus on the first side when comparing to a constant
first system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

open Search Exposure Filter

variable {L M : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    (S : ScorePair L M)

structure Tests (p : Score L) (q : Score M) : Prop where
  bp : p.Bounded
  bq : q.Bounded
  call : (q ⊔ 0).mean ≤ S.ratio * (p ⊔ 0).mean
  test (x y) : S.rel x y →
    (q ⊓ 0).mean + (y ⊔ 0).mean ≤ S.ratio * (p ⊔ x).mean

structure Compared (d : L → EReal) (e : M → EReal) : Prop where
  left : Tame d
  right : Tame e
  endpt : e ⊤ = S.ratio * d ⊤
  tests {x y} : S.rel x y → ∃ p q, S.Tests p q ∧
    Trial d (fee x) p ∧ Trial e (fee y) q ∧ d ⊤ + x.mean = p.mean

variable {S} {d : L → EReal} {e : M → EReal} {x : Score L} {y : Score M}

private theorem shadow_cost {p q} (T : S.Tests p q) {u v} (h : S.cut u v) :
    S.ratio * fee p u ≤ S.ratio * p.mean - (q ⊓ 0).mean := by
  rcases h with ⟨x,y,h,rfl,rfl⟩
  obtain ⟨a,b,ha,hb⟩ := T.bp
  let m := max 0 (max (-a) b)
  have hm : 0 ≤ m := le_max_left ..
  have hm' : p.InRange (-m) m := by
    have hlo : -m ≤ a := neg_le.mp (le_trans (le_max_left ..) (le_max_right ..))
    have hhi : b ≤ m := le_trans (le_max_right ..) (le_max_right ..)
    exact ⟨(Score.constant_mono hlo).trans ha, hb.trans (Score.constant_mono hhi)⟩
  have step (r) (hr : 0 < r) :
      (q ⊓ 0).mean ≤ S.ratio * (p.mean - fee p (x.gt 0) + loss x m r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (shadow h.bounded.1.l2.l1 hm hr hm') S.pos.le)
    rw [mul_sub, le_sub_iff_add_le, ← ((h.test m r).sup S.zero).mean]
    exact T.test _ _ (h.test m r)
  have E := ge_of_tendsto ((tendsto_const_nhds.add (loss_tendsto x m)).const_mul S.ratio)
    (eventually_nhdsWithin_of_forall step)
  linarith

private theorem distribute (a : ℝ) (ha : 0 ≤ a) (x : EReal) (y : ℝ) :
    a * x + ↑(a*y) = (a : EReal) * (x + y) := by
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha)
    (EReal.coe_ne_top _), EReal.coe_mul]

private theorem forward (C : S.Compared d e) (h : S.rel x y) {u v} (hu : S.cut u v) :
    ∃ w, S.ratio * d u + ↑(S.ratio * fee x u) ≤ e w + fee y w := by
  obtain ⟨p,q,T,T₁,T₂,ht⟩ := C.tests h
  have ht' : e ⊤ + y.mean = ↑(S.ratio * p.mean) := by
    rw [C.endpt, h.mean, distribute _ S.pos.le, ht, EReal.coe_mul]
  obtain ⟨w,hw⟩ := yield_witness _ T₂ ht'.ge
  refine ⟨w, le_trans ?_ hw⟩
  refine le_trans ?_ (EReal.coe_le_coe_iff.mpr (shadow_cost T hu))
  rw [distribute _ S.pos.le, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (majorant C.left h.bounded.1 T.bp T₁ u)
    (EReal.coe_nonneg.mpr S.pos.le)

private theorem reverse (C : S.Compared d e) (h : S.rel x y) (v : M) :
    ∃ w, ↑(S.ratio⁻¹) * e v + ↑(S.ratio⁻¹ * fee y v) ≤ d w + fee x w := by
  obtain ⟨p,q,T,T₁,T₂,ht⟩ := C.tests h
  obtain ⟨w,hw⟩ := yield_witness _ T₁ ht.ge
  refine ⟨w, le_trans ?_ hw⟩
  have h' : S.ratio⁻¹ * fee q v ≤ (p ⊔ 0).mean := by
    rw [inv_mul_le_iff₀ S.pos]
    exact (fee_call T.bq v).trans T.call
  rw [mean_sub T.bp]
  refine le_trans ?_ (EReal.coe_le_coe_iff.mpr h')
  have hr := inv_nonneg.mpr S.pos.le
  rw [distribute _ hr, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (majorant C.right h.bounded.2 T.bq T₂ v)
    (EReal.coe_nonneg.mpr hr)

theorem Compared.cut (C : S.Compared d e) {u v} (hu : S.cut u v) :
    e v = S.ratio * d u := by
  obtain ⟨x,y,h,rfl,rfl⟩ := hu
  apply le_antisymm
  · have hc : ↑(S.ratio⁻¹) * e (y.gt 0) ≤ d (x.gt 0) := by
      refine peel C.left h.bounded.1.l2.l1 _ (fun m r => ?_)
      have H := reverse C (h.test m r) (y.gt 0)
      unfold fee at H
      rwa [h.value, inv_mul_cancel_left₀ S.pos.ne'] at H
    have hc' := mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.mpr S.pos.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ S.pos.ne', EReal.coe_one, one_mul] at hc'
  · refine peel C.right h.bounded.2.l2.l1 _ (fun m r => ?_)
    rw [h.value]
    exact forward C (h.test m r) (h.gt 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
