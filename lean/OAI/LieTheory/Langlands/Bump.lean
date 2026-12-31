module

public import OAI.LieTheory.Langlands.Local
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth cutoffs
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg Set

variable [IsMatrixLie G]

lemma isC_of_tsupport {f : G → E} (h : ∀ g ∈ tsupport f, IsCAt n f g) :
    IsC n f := by
  refine isC_iff_isCAt.mpr fun g => ?_
  by_cases hg : g ∈ tsupport f
  · exact h g hg
  · exact isCAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hg)

lemma exists_smooth_tsupport_local {x : G} {s : Set G} (hs : s ∈ 𝓝 x) :
    ∃ f : G → ℝ, Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ s ∧
      (∀ y, f y ∈ Icc 0 1) ∧ f =ᶠ[𝓝 x] 1 := by
  classical
  let e (X : LieAlg G) := x * exp X
  have ce : Continuous e := continuous_const.mul continuous_exp
  let p (g : G) := log (x⁻¹ * g)
  have hp : IsCAt ω p x := IsCAt.comp_mul_left (by rw [inv_mul_cancel]; exact isCAt_log)
  have hr : ∀ᶠ g in 𝓝 x, e (p g) = g := by
    have ht : Tendsto (fun g => x⁻¹ * g) (𝓝 x) (𝓝 1) := by
      rw [← inv_mul_cancel x]
      exact (continuous_const.mul continuous_id').tendsto x
    filter_upwards [ht.eventually eventually_exp_log] with g hg
    unfold e p; rw [hg, mul_inv_cancel_left]
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp
    (inter_mem hs ((hp.eventually (by simp)).and hr))
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (tendsto_coord x (hu.mem_nhds hxu))
  let b : ContDiffBump (0 : LieAlg G) := ⟨r/2, r, by positivity, by linarith⟩
  let f := u.indicator (fun y => b (p y))
  have hc := (isCompact_closedBall (0 : LieAlg G) r).image ce
  have hsub : tsupport f ⊆ e '' Metric.closedBall 0 r := by
    refine closure_minimal (fun y hy => ?_) hc.isClosed
    change f y ≠ 0 at hy
    have hyu : y ∈ u := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hm : b (p y) ≠ 0 := by simpa [f, hyu] using hy
    exact ⟨p y, show p y ∈ Metric.closedBall 0 b.rOut by
      rw [← b.tsupport_eq]; exact subset_tsupport _ hm, (hus hyu).2.2⟩
  have hsu : tsupport f ⊆ u := hsub.trans (image_subset_iff.mpr hr')
  refine ⟨f, isC_of_tsupport fun g hg => ?_,
    hc.of_isClosed_subset (isClosed_tsupport _) hsub, fun y hy => (hus (hsu hy)).1,
    fun y => ?_, ?_⟩
  · refine (((hus (hsu hg)).2.1.of_le le_top).postcomp
      b.contDiff.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hu.mem_nhds (hsu hg)] with y hy using indicator_of_mem hy _
  · by_cases hy : y ∈ u
    · unfold f; rw [indicator_of_mem hy]; exact ⟨b.nonneg, b.le_one⟩
    · simp [f, hy]
  · have ht : Tendsto p (𝓝 x) (𝓝 0) := by
      simpa only [ContinuousAt, p, inv_mul_cancel, log_one] using hp.continuousAt
    filter_upwards [hu.mem_nhds hxu, ht.eventually b.eventuallyEq_one] with y hy hy'
    exact (indicator_of_mem hy _).trans hy'

lemma exists_smooth_tsupport {K s : Set G} (hK : IsCompact K) (hs : s ∈ 𝓝ˢ K) :
    ∃ f : G → ℝ, Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ s ∧
      (∀ y, f y ∈ Icc 0 1) ∧ f =ᶠ[𝓝ˢ K] 1 := by
  refine hK.induction_on (p := fun t => ∃ f : G → ℝ, Smooth f ∧ HasCompactSupport f ∧
    tsupport f ⊆ s ∧ (∀ y, f y ∈ Icc 0 1) ∧ f =ᶠ[𝓝ˢ t] 1) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0, isC_const, HasCompactSupport.zero,
      by simp, by simp, by simp [EventuallyEq]⟩
  · rintro _ _ h ⟨f, hf, hc, hs, hi, he⟩
    exact ⟨f, hf, hc, hs, hi, he.filter_mono (nhdsSet_mono h)⟩
  · rintro t u ⟨f, hf, cf, sf, fi, ef⟩ ⟨g, hg, cg, sg, gi, eg⟩
    have hsub := tsupport_binop_subset (fun a b => 1 - (1 - a) * (1 - b)) (by simp) f g
    refine ⟨fun y => 1 - (1 - f y) * (1 - g y),
      isC_const.sub ((isC_const.sub hf).mul (isC_const.sub hg)),
      (cf.union cg).of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (union_subset sf sg), fun y => ?_, ?_⟩
    · have hf0 := sub_nonneg.mpr (fi y).2
      have hg0 := sub_nonneg.mpr (gi y).2
      exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hg0 (sub_le_self _ (fi y).1)).trans (sub_le_self _ (gi y).1)), sub_le_self _ (mul_nonneg hf0 hg0)⟩
    · rw [nhdsSet_union, EventuallyEq, eventually_sup]
      constructor
      · filter_upwards [ef] with y hy; simp [hy]
      · filter_upwards [eg] with y hy; simp [hy]
  · intro x hx
    obtain ⟨f, hf, cf, sf, fi, ef⟩ := exists_smooth_tsupport_local
      (mem_nhdsSet_iff_forall.mp hs x hx)
    obtain ⟨u, hu, ou, xu⟩ := mem_nhds_iff.mp ef
    exact ⟨u, mem_nhdsWithin_of_mem_nhds (ou.mem_nhds xu),
      f, hf, cf, sf, fi, mem_nhdsSet_iff_forall.mpr
        fun _ hy => mem_of_superset (ou.mem_nhds hy) hu⟩

open _root_.MeasureTheory

lemma exists_smooth_nonneg_integral_one [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {x : G} {s : Set G} (hs : s ∈ 𝓝 x) :
    ∃ f : G → ℝ, Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ s ∧
      (∀ y, 0 ≤ f y) ∧ ∫ y, f y ∂μ = 1 := by
  obtain ⟨b, hb, cb, sb, bi, he⟩ := exists_smooth_tsupport_local hs
  have hp : 0 < ∫ y, b y ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hb.continuous
      (hb.continuous.integrable_of_hasCompactSupport cb) (fun y => (bi y).1)
      (show b x ≠ 0 by rw [he.eq_of_nhds]; exact one_ne_zero)
  refine ⟨fun y => (∫ z, b z ∂μ)⁻¹ * b y, isC_const.mul hb,
    cb.mul_left, tsupport_mul_subset_right.trans sb,
    fun y => mul_nonneg (inv_nonneg.mpr hp.le) (bi y).1, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

end OAI.LieTheory.Langlands
