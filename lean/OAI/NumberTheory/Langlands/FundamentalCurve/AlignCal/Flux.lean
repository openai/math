module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Dini.DiniCalc
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section

open Filter Topology MeasureTheory

/-- One component of a flux, with a pointwise upper derivative certificate. -/
structure Flux (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : E
  f : E → ℝ
  bound : E → ℝ
  cont : Continuous f
  support : HasCompactSupport f
  upper : ∃ B, ∀ x, bound x ≤ B
  dini : ∀ x, Dini (fun t => f (x + t • v)) (bound x)

namespace Flux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def diff (F : Flux E) (t : ℝ) (x : E) := (F.f (x + t • F.v) - F.f x) / t

section

variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ] (F : Flux E)

omit [ProperSpace E] in
theorem integral_diff (t : ℝ) : ∫ x, F.diff t x ∂μ = 0 := by
  have hi : Integrable F.f μ := F.cont.integrable_of_hasCompactSupport F.support
  unfold diff
  rw [integral_div, integral_sub (hi.comp_add_right _) hi,
    integral_add_right_eq_self, sub_self, zero_div]

omit [ProperSpace E] in
theorem integrable_diff (t : ℝ) : Integrable (F.diff t) μ := by
  have hi : Integrable F.f μ := F.cont.integrable_of_hasCompactSupport F.support
  exact ((hi.comp_add_right _).sub hi).div_const _

theorem diff_bound : ∃ g : E → ℝ, 0 ≤ g ∧ Integrable g μ ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x, F.diff t x ≤ g x := by
  classical
  obtain ⟨B, hB⟩ := F.upper
  obtain ⟨r, hr⟩ := F.support.isCompact.isBounded.subset_closedBall 0
  let K := Metric.closedBall (0 : E) (r + ‖F.v‖)

  refine ⟨K.indicator (fun _ => max 0 B), fun x => ?_, ?_, fun t ht x => ?_⟩
  · exact Set.indicator_nonneg (fun _ _ => le_max_left ..) x
  · refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
    exact integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne
  rcases ht with ⟨ht, ht1⟩
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    apply le_trans _ (le_max_right _ _)
    apply (div_le_iff₀ ht).mpr
    have h : Continuous (fun s : ℝ => F.f (x + s • F.v)) :=
      F.cont.comp (by fun_prop)
    have hn := Dini.mean_value (b := B) h (fun u => by
      simp_rw [add_smul, ← add_assoc]
      exact (F.dini _).mono (hB _)) ht.le
    simp only [zero_smul, add_zero] at hn
    linarith
  · rw [Set.indicator_of_notMem hx]
    have hh : ∀ s : E, ‖s‖ ≤ ‖F.v‖ → F.f (x + s) = 0 := by
      intro s hs
      contrapose! hx
      have hm := hr (subset_tsupport F.f (show x + s ∈ Function.support F.f from hx))
      simpa [K, Metric.mem_closedBall] using
        calc ‖x‖ = ‖x + s - s‖ := by simp
          _ ≤ ‖x + s‖ + ‖s‖ := norm_sub_le ..
          _ ≤ _ := add_le_add (by simpa using hm) hs
    have h0 : F.f x = 0 := by simpa using hh 0 (by simp)
    unfold diff
    rw [h0, hh, sub_self, zero_div]
    simpa [norm_smul, abs_of_pos ht] using mul_le_of_le_one_left (norm_nonneg F.v) ht1

end

/-- One-sided divergence contradiction. No regularity of certificates needed. -/
theorem impossible {ι : Type*} [Fintype ι] (F : ι → Flux E)
    (d : E → ℝ) (hd : Continuous d) (hs : HasCompactSupport d)
    (hn : 0 ≤ d) (hp : 0 < d 0)
    (h : ∀ x, (∑ i, (F i).bound x) + d x ≤ 0) : False := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  choose g hgn hg hbound using fun i => (F i).diff_bound μ
  have hi : Integrable d μ := hd.integrable_of_hasCompactSupport hs
  let Q (t : ℝ) (x : E) := (∑ i, (F i).diff t x) + d x
  have hin (t : ℝ) : Integrable (Q t) μ :=
    (integrable_finsetSum _ fun i _ => (F i).integrable_diff μ t).add hi
  have hlim : Tendsto (fun t => ∫ x, max 0 (Q t x) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _ : E, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (∑ i, g i x) + d x) ?_ ?_
      ((integrable_finsetSum _ (fun i _ => hg i)).add hi) ?_
    · exact .of_forall fun t => (integrable_zero _ _ μ).sup (hin t) |>.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (le_max_left ..)]

      exact max_le
        (add_nonneg (Finset.sum_nonneg fun i _ => hgn i x) (hn x))
        (add_le_add (Finset.sum_le_sum fun i _ => hbound i t ht x) le_rfl)
    · refine .of_forall fun x => ?_
      apply tendsto_order.mpr
      refine ⟨fun _ hx => .of_forall fun _ => hx.trans_le (le_max_left ..), ?_⟩
      intro b hb
      obtain ⟨c, hc, hcb⟩ := exists_between hb
      have hm := Dini.sum Finset.univ (fun i _ => (F i).dini x)
      filter_upwards [hm (c - d x) (by have := h x; linarith)] with t ht
      simp only [zero_smul, add_zero, ← Finset.sum_sub_distrib, Finset.sum_div] at ht
      exact max_lt hb (((le_sub_iff_add_le).mp ht).trans_lt hcb)
  rw [integral_zero] at hlim
  apply (integral_pos_of_integrable_nonneg_nonzero hd hi hn hp.ne').not_ge
  apply ge_of_tendsto hlim
  refine .of_forall fun t => ?_
  calc
    _ = ∫ x, Q t x ∂μ := by
      unfold Q
      rw [integral_add (integrable_finsetSum _ (fun i _ => (F i).integrable_diff μ t)) hi,
        integral_finsetSum _ (fun i _ => (F i).integrable_diff μ t)]
      simp only [integral_diff, Finset.sum_const_zero, zero_add]
    _ ≤ _ := integral_mono (hin t) ((integrable_zero _ _ μ).sup (hin t)) fun _ => le_max_right ..

end Flux
end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
