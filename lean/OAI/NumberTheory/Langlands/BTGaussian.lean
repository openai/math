module

public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.SquareChain
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Gaussian displacement laws

Continuity and criterion via dyadic square chains, as in P1 recession (replication).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands Probability.Langlands


lemma map_gaussian_std (m : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x ↦ √v * x + m) = gaussianReal m v := by
  change Measure.map ((· + m) ∘ (√v * ·)) _ = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)

lemma continuous_callPayoff_gaussianReal (s : ℝ) :
    Continuous fun p : ℝ × ℝ≥0 ↦ callPayoff (gaussianReal p.1 p.2) s := by
  conv => arg 1; ext p; rw [← map_gaussian_std]
  unfold callPayoff
  conv => arg 1; ext p; rw [integral_map (by fun_prop) (by fun_prop)]
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨u, hu⟩ := exists_gt p.1
  obtain ⟨v, hv⟩ := exists_gt (√p.2)
  refine continuousAt_of_dominated (bound := fun x ↦ max (v * |x| + u - s) 0)
    (.of_forall fun _ ↦ by fun_prop) ?_ ?_ (.of_forall fun _ ↦ by fun_prop)
  · have hc : ContinuousAt (fun q : ℝ × ℝ≥0 ↦ √q.2) p := by fun_prop
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hu),
      hc.eventually (gt_mem_nhds hv)] with q h1 h2
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le_max (sub_le_sub_right (add_le_add ?_ h1.le) _) le_rfl
    exact (mul_le_mul_of_nonneg_left (le_abs_self x) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h2.le (abs_nonneg x))
  · have h : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    exact (((h.abs.const_mul _).add (integrable_const _)).sub
      (integrable_const _)).sup (integrable_const _)


section

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {x y : X}

lemma isCenteredL2_displacement (hX : BT.mass X = 1) (h : rk x = rk y) :
    IsCenteredL2 (displacement x y) where
  prob := ⟨by
    rw [← ofReal_measureReal (μ := displacement x y), displacement_univ, hX, ENNReal.ofReal_one]⟩
  integrable_sq := (memLp_displacement ..).integrable_sq
  mean := by rw [integral_displacement, h, sub_self]

lemma excTail_displacement (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    excTail (displacement x y) s = tail₂ x y s := by
  rw [excTail, integral_tail_displacement x y hs, Real.sqrt_sq (tail₂_nonneg ..)]

variable [MetricSpace X] [BTMetric X]

lemma dist_chop_eq_excTail (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    dist y (chop x y s) = excTail (displacement x y) s := by
  rw [excTail_displacement _ _ hs, dist_comm, dist_chop_self _ _ hs]

lemma displacement_eq_gaussianReal (h : IsGaussian (displacement x y)) :
    displacement x y =
    gaussianReal (rk y - rk x) (dist x y ^ 2 - (rk y - rk x) ^ 2).toNNReal := by
  convert h.eq_gaussianReal _ using 1
  rw [variance_eq_sub (memLp_displacement ..)]
  simp only [id_eq, Pi.pow_apply, integral_displacement, integral_sq_displacement,
    BTMetric.dist_eq_d₂]


lemma isClosed_isGaussian_displacement :
    IsClosed {p : X × X | IsGaussian (displacement p.1 p.2)} := by
  let μ (p : X × X) := gaussianReal (rk p.2 - rk p.1)
    (dist p.1 p.2 ^ 2 - (rk p.2 - rk p.1) ^ 2).toNNReal
  have he (p : X × X) : IsGaussian (displacement p.1 p.2) ↔
      ∀ s, callPayoff (μ p) s = gap p.2 (shift p.1 s) := by
    constructor
    · intro h s
      dsimp [μ]
      rw [← displacement_eq_gaussianReal h, callPayoff_displacement]
    · intro h
      have : IsGaussian (μ p) := by unfold μ; infer_instance
      have hi : Integrable id (μ p) :=
        (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      rw [displacement_eq _ _ hi h]
      assumption
  simp_rw [he, Set.ofPred_forall]
  refine isClosed_iInter fun s ↦ isClosed_eq ?_ ?_
  · have hc : Continuous (fun p : X × X ↦ rk p.2 - rk p.1) :=
      (BTMetric.continuous_rk.comp continuous_snd).sub
        (BTMetric.continuous_rk.comp continuous_fst)
    exact (continuous_callPayoff_gaussianReal s).comp (hc.prodMk (continuous_real_toNNReal.comp
      (((continuous_fst.dist continuous_snd).pow 2).sub (hc.pow 2))))
  · exact BTMetric.continuous_gap.comp (continuous_snd.prodMk
      (BTMetric.continuous_shift.comp (continuous_fst.prodMk continuous_const)))


lemma BT.displacement_left_interp [BT.Flat X] (x y : X) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    displacement x (interp x y t) = (displacement x y).map (t * ·) := by
  simpa [BT.interp_eq_apt, Ramp.mix_apply _ _ ht ht'] using
    BT.displacement_apt x y 0 ((0 : Ramp).mix .id t)

end

namespace DyadicTail

variable {X : ℕ → Type*} [∀ n, Lattice (X n)] [∀ n, Ranked (X n)] [∀ n, BT (X n)]
  {x y z : ∀ n, X n}

lemma symm (h : DyadicTail (fun n ↦ displacement (x n) (y n))) :
    DyadicTail (fun n ↦ displacement (y n) (x n)) := fun s hs ↦
  (h s hs).congr fun n ↦ by
    rw [excTail_displacement _ _ hs.le, excTail_displacement _ _ hs.le, tail₂_comm]

lemma trans (h : DyadicTail (fun n ↦ displacement (x n) (y n)))
    (k : DyadicTail (fun n ↦ displacement (y n) (z n))) :
    DyadicTail (fun n ↦ displacement (x n) (z n)) := by
  intro s hs
  have ht := half_pos hs
  have ht' := (h _ ht).add (k _ ht)
  rw [add_zero] at ht'
  refine squeeze_zero (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (excTail_nonneg ..)) ?_ ht'
  intro n
  rw [← mul_add, excTail_displacement _ _ hs.le, excTail_displacement _ _ ht.le,
    excTail_displacement _ _ ht.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  simpa using tail₂_triangle (x n) (y n) (z n) (s/2) (s/2)


variable [∀ n, MetricSpace (X n)] [∀ n, BTMetric (X n)] [∀ n, BT.Flat (X n)]

lemma displacement_interp (h : DyadicTail (fun n ↦ displacement (z n) (x n)))
    (k : DyadicTail (fun n ↦ displacement (z n) (y n))) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    DyadicTail (fun n ↦ displacement (z n) (interp (x n) (y n) t)) := by
  have : ∀ n, CAT0 (X n) := fun _ ↦ BT.cat _
  rcases ht.eq_or_lt with he|hp
  · simpa [← he]
  refine h.trans ?_
  simp_rw [BT.displacement_left_interp _ _ ht ht']
  exact (h.symm.trans k).scale hp.ne'

end DyadicTail

end OAI.NumberTheory.Langlands
