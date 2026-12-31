module

public import OAI.NumberTheory.Langlands.Degree.Capacity
public import OAI.NumberTheory.Langlands.Charges
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.MeasureTheory.Group.Convolution
import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.Degree.OptCharges
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Capacity tensor formula

If the slope law is convolution even with penalties at a given cut
`a`, then capacity at that cut transforms by convolution.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Degree

open Probability.Langlands

open Filter MeasureTheory
open scoped NNReal Topology

variable {L M N : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M] [CompleteLattice N] [Ranked N] [CutOK N]
  (D : Degree L) (E : Degree M) (H : Degree N)

lemma integrable_capacity (a : L) (v : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable id μ) :
    Integrable (fun t => D.capacity a (v+t)) μ := by
  refine (integrable_callPayoff_sub D.hn_l1 h (-v)).mono'
    (((D.continuous_capacity a).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (D.capacity_nonneg ..), ← D.profit_eq_callPayoff, sub_eq_add_neg, ← neg_add,
    ← capacity_top]
  exact D.capacity_mono le_top _

lemma concentration_capacity (a : L) (v r : ℝ) :
    |(∫ t, D.capacity a (v+t) ∂E.hn.law) - rk (⊤ : M) * D.capacity a (v+r)| ≤
      (∫ t, |t-r| ∂E.hn.law) * rk a := by
  have hi := D.integrable_capacity a v E.hn_l1
  have hu : Integrable (fun t => |t-r| * rk a) E.hn.law :=
    ((show Integrable id _ from E.hn_l1).sub (integrable_const _)).abs.mul_const _
  rw [← E.hn.law_real_univ, ← smul_eq_mul, ← integral_const, ← integral_sub hi (integrable_const _),
    ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (hi.sub (integrable_const _)).abs hu
  intro t
  simpa only [Pi.sub_apply, add_sub_add_left_eq_sub] using D.abs_capacity_sub_le a (v+t) (v+r)

lemma capacity_top_conv (h : H.hn.law = D.hn.law ∗ E.hn.law) (v : ℝ) :
    H.capacity ⊤ v = ∫ t, D.capacity ⊤ (v+t) ∂E.hn.law := by
  rw [capacity_top, H.profit_eq_callPayoff, h, callPayoff_conv D.hn_l1 E.hn_l1]
  simp only [capacity_top, profit_eq_callPayoff, sub_eq_add_neg, neg_add]

lemma capacity_of_penalize_conv (a : L) (c : N)
    (h : ∀ s, (H.penalize c s).hn.law = (D.penalize a s).hn.law ∗ E.hn.law) (v : ℝ) :
    H.capacity c v = ∫ t, D.capacity a (v+t) ∂E.hn.law := by
  refine tendsto_nhds_unique ((H.tendsto_capacity_penalize_top c v).congr
    (fun s => capacity_top_conv _ _ _ (h s) v)) ?_
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun s => ((D.penalize a s).integrable_capacity ⊤ v E.hn_l1).1)
    (.of_forall fun s => .of_forall fun t => ?_)
    ((D.penalize a 0).integrable_capacity ⊤ v E.hn_l1)
    (.of_forall fun _ => D.tendsto_capacity_penalize_top ..)
  rw [Real.norm_of_nonneg (capacity_nonneg ..)]
  exact D.capacity_penalize_antitone _ _ _ zero_le

/-- Convolution under every charge list on the left factor,
lifted through the cylinder `f`. -/
structure TensorLaw (f : L → N) : Prop where
  convolution (J : CutTilt L) :
    (H + (J.refMap f).charges).hn.law = (D + J.charges).hn.law ∗ E.hn.law

namespace TensorLaw

variable {D E H} {f : L → N} (h : TensorLaw D E H f)
include h

omit [CutOK M] in
lemma charges (J : CutTilt L) :
    TensorLaw (D + J.charges) E (H + (J.refMap f).charges) f :=
  ⟨fun K => by
    rw [add_assoc, add_assoc, ← CutTilt.charges_append, ← CutTilt.charges_append,
      ← CutTilt.refMap_append]
    exact h.convolution _⟩

lemma capacity (a : L) (v : ℝ) :
    H.capacity (f a) v = ∫ t, D.capacity a (v+t) ∂E.hn.law := by
  refine capacity_of_penalize_conv D E H _ _ (fun s => ?_) v
  simpa only [penalize, CutTilt.refMap_cons, CutTilt.refMap_nil, CutTilt.charges_cons,
    CutTilt.charges_nil, add_zero] using h.convolution [(s, a)]

lemma concentration (a : L) (v r : ℝ) :
    |H.capacity (f a) v - rk (⊤ : M) * D.capacity a (v+r)| ≤
      (∫ t, |t-r| ∂E.hn.law) * rk a := by
  rw [h.capacity]
  exact concentration_capacity ..

lemma capacity_neutral (ht : E.total = 0) (hp : E.profit 0 = 0) (a : L) (v : ℝ) :
    H.capacity (f a) v = rk (⊤ : M) * D.capacity a v := by
  have hi : Integrable (fun t => t) E.hn.law := E.hn_l1
  have hm : (∫ t, t ∂E.hn.law) = 0 := E.mean_hn.trans ht
  have hc : (∫ t, max t 0 ∂E.hn.law) = 0 := by
    simpa only [E.profit_eq_callPayoff, callPayoff, sub_zero] using hp
  have hz : (∫ t, |t - 0| ∂E.hn.law) = 0 := by
    have e (t : ℝ) : |t - 0| = 2*max t 0 - t := by
      rw [sub_zero]
      rcases le_total t 0 with h|h
      · rw [abs_of_nonpos h, max_eq_right h, mul_zero, zero_sub]
      · rw [abs_of_nonneg h, max_eq_left h, two_mul, add_sub_cancel_right]
    simp_rw [e]
    have hi' : Integrable (fun t => max t 0) E.hn.law := hi.sup (integrable_const 0)
    rw [integral_sub (hi'.const_mul 2) hi, integral_const_mul, hc, hm, mul_zero, sub_zero]
  have := h.concentration a v 0
  rwa [hz, zero_mul, abs_nonpos_iff, sub_eq_zero, add_zero] at this

end TensorLaw

end OAI.NumberTheory.Langlands.Degree
