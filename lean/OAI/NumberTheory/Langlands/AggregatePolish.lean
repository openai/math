module

public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.BTGaussian
import OAI.NumberTheory.Langlands.LMS.Paste
import OAI.NumberTheory.Langlands.SquareChain

/-! # Smoothness of uniformly bounded Gaussian sections -/

public section

namespace OAI.NumberTheory.Langlands
open ProbabilityTheory _root_.MeasureTheory Filter Topology

theorem exists_uniform_excTail (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s, 0 ≤ s → s ≤ M →
      excTail (gaussianReal 0 (s ^ 2).toNNReal) c ≤ ε := by
  let W := max M 0
  have hm (v) : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have ht : Tendsto (fun b => W * excTail (gaussianReal 0 1) b) atTop (𝓝 0) := by
    simpa using (tendsto_excTail (hm 1)).const_mul W
  obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨W*b,mul_nonneg (le_max_right ..) hb, fun s hs hs' => ?_⟩
  have se : s ≤ W := hs'.trans (le_max_left ..)
  calc
    _ ≤ excTail _ (|s| * b) := antitone_excTail (hm _)
      (mul_le_mul_of_nonneg_right ((abs_of_nonneg hs).le.trans se) hb)
    _ = s * excTail (gaussianReal 0 1) b := by
      have e : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 (s ^ 2).toNNReal := by
        rw [← map_gaussian_std 0 (s ^ 2).toNNReal, Real.coe_toNNReal _ (sq_nonneg s), Real.sqrt_sq hs]
        simp only [add_zero]
      rw [← e, excTail_scale, abs_of_nonneg hs]
    _ ≤ W * _ := mul_le_mul_of_nonneg_right se (excTail_nonneg ..)
    _ ≤ ε := h.le

namespace LMS.Sections

open Geometry.Langlands Probability.Langlands

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : LMS C} {L : Ω → LMS C} (s : Sections S μ L) {A : Row C}

theorem good_gaussian (ha : s.AllBounded) {x : S A}
    (hg : ∀ᵐ i ∂μ, displacement 0 (s.rep x i) = gaussianReal 0 (dist (s.rep x i) 0 ^ 2).toNNReal)
    (hb : ∃ M, ∀ᵐ i ∂μ, dist (s.rep x i) 0 ≤ M) :
    s.Good x := by
  obtain ⟨M,hM⟩ := hb
  refine s.complete x (fun ε hε => ?_)
  obtain ⟨c,hc,h⟩ := exists_uniform_excTail M hε
  refine ⟨chop 0 x c, ha (isScalarBound_chop ..), ?_⟩
  filter_upwards [hM,hg,s.rep_chop 0 x c] with i hi hgi e
  rw [e, s.rep_zero_exact, dist_chop_eq_excTail _ _ hc, hgi]
  exact h _ dist_nonneg hi

/-- A Gaussian identity with continuous variance passes from almost sure
to every fiber, by continuity of the stop-loss transforms. -/
theorem gaussian_of_ae [μ.IsOpenPosMeasure]
    {x y : S A} (hx : s.Good x) (hy : s.Good y)
    {v : Ω → NNReal} (hv : Continuous v)
    (hg : ∀ᵐ i ∂μ, displacement (s.rep x i) (s.rep y i) = gaussianReal 0 (v i)) (i) :
    displacement (s.rep x i) (s.rep y i) = gaussianReal 0 (v i) := by
  apply displacement_eq _ _ ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  intro a
  rw [← hx.rep_shift]
  have hc : Continuous (fun i => callPayoff (gaussianReal 0 (v i)) a) :=
    (continuous_callPayoff_gaussianReal a).comp (continuous_const.prodMk hv)
  refine congrFun (Measure.eq_of_ae_eq (μ := μ) ?_ hc (s.continuous_gap hy (hx.shift a))) i
  filter_upwards [hg] with j hj
  rw [← hj, callPayoff_displacement, hx.rep_shift]

end LMS.Sections
end OAI.NumberTheory.Langlands
