module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Expand
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.Probability.Langlands.Capped

/-!
# Bounded heat laws across a frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Probability.Langlands

open MeasureTheory Filter Real
open scoped Topology

/-- Probability law confined to [-M,M]. -/
structure Boxed (μ : Measure ℝ) (M : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  bound : ∀ᵐ t ∂μ, |t| ≤ M

lemma span_of_ae {f : ℝ → ℝ} {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : Continuous f) (h : ∀ᵐ t ∂μ, f t ∈ Set.Icc a b) :
    (∫ t, f t ∂μ) ∈ Set.Icc a b := by
  have fi : Integrable f μ :=
    .of_bound hf.aestronglyMeasurable (max (-a) b) (h.mono fun _ ht => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le.mp (le_max_left ..)).trans ht.1, ht.2.trans (le_max_right ..)⟩)
  constructor
  · simpa using integral_mono_ae (integrable_const _) fi (h.mono fun _ ht => ht.1)
  · simpa using integral_mono_ae fi (integrable_const _) (h.mono fun _ ht => ht.2)

lemma span_limit {I} (U : UFrame I) (f : I → ℝ) {a b}
    (h : ∀ᶠ i in U.f, f i ∈ Set.Icc a b) :
    ∃ z ∈ Set.Icc a b, Tendsto f U.f (𝓝 z) :=
  isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (f := U.ultra.map f) (le_principal_iff.mpr h)

namespace Boxed

variable {μ : Measure ℝ} {M : ℝ}

lemma mean (h : Boxed μ M) :
    (∫ t, t ∂μ) ∈ Set.Icc (-M) M :=
  letI := h.prob
  span_of_ae continuous_id' (h.bound.mono fun _ ht => abs_le.mp ht)

lemma square (h : Boxed μ M) :
    (∫ t, t^2 ∂μ) ∈ Set.Icc 0 (M^2) :=
  letI := h.prob
  span_of_ae (by fun_prop) (h.bound.mono fun _ ht => ⟨sq_nonneg _,sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2⟩)

lemma heat (h : Boxed μ M) {J} (hJ : 0 < J) :
    thermalZ μ J ∈ Set.Icc (exp (-M/J)) (exp (M/J)) :=
  letI := h.prob
  span_of_ae (by fun_prop) (h.bound.mono fun _ ht =>
    ⟨exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp ht).1 hJ.le),
      exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp ht).2 hJ.le)⟩)

lemma positive (h : Boxed μ M) {J} (hJ : 0 < J) :
    0 < thermalZ μ J := (exp_pos _).trans_le (h.heat hJ).1

end Boxed

lemma Expand.frame {q : ℝ → ℝ} {m v} (h : Expand q m v)
    {I} (U : UFrame I) (μ : I → Measure ℝ) {M : ℝ}
    (b : ∀ᶠ i in U.f, Boxed (μ i) M)
    (ht : ∀ J, 0 < J → Tendsto (fun i => thermalZ (μ i) J) U.f (𝓝 (q J))) :
    Tendsto (fun i => ∫ t, t ∂μ i) U.f (𝓝 m) ∧ Tendsto (fun i => ∫ t, t^2 ∂μ i) U.f (𝓝 v) := by
  obtain ⟨m',_,hm⟩ := span_limit U _ (b.mono fun _ hi => hi.mean)
  obtain ⟨v',_,hv⟩ := span_limit U _ (b.mono fun _ hi => hi.square)
  have ex : Expand q m' v' := by
    apply of_compact_error (K := M)
    filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0] with J hM hJ
    apply le_of_tendsto ((((ht J hJ).sub_const 1).sub (hm.div_const J)).const_mul (J^2)
      |>.dist (hv.div_const 2))
    filter_upwards [b] with i hi
    have := hi.prob
    exact compact_error _ hi.bound hJ hM
  obtain ⟨rfl,rfl⟩ := h.unique ex
  exact ⟨hm,hv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
