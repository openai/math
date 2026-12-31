module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.Probability.Langlands.Call
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calls under convolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory

def convolve (μ ν : Measure ℝ) :=
  (prodOrZero μ ν).map (fun p => p.1 + p.2)

variable {μ ν : Measure ℝ}

theorem convolve_eq (μ ν : Measure ℝ) [SFinite ν] :
    convolve μ ν = (μ.prod ν).map (fun p => p.1 + p.2) := by
  rw [convolve, prodOrZero_eq_prod]

instance [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (convolve μ ν) := by
  rw [convolve_eq]; infer_instance

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem convolve_comm (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    convolve μ ν = convolve ν μ := by
  simp only [convolve_eq]
  rw [← Measure.prod_swap, Measure.map_map measurable_add measurable_swap]
  congr 1
  funext
  exact add_comm ..

@[simp] theorem mass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (convolve μ ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
  simp [convolve_eq, Measure.real, Measure.map_apply measurable_add]
  rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

theorem first (hm : Integrable id μ) (hn : Integrable id ν) :
    Integrable id (convolve μ ν) := by
  rw [convolve_eq]
  exact (integrable_id_map measurable_add.aemeasurable).2 ((hm.comp_fst _).add (hn.comp_snd _))

theorem mean (hm : Integrable id μ) (hn : Integrable id ν) :
    (∫ x, x ∂(convolve μ ν)) =
      ν.real Set.univ * (∫ x, x ∂μ) + μ.real Set.univ * (∫ x, x ∂ν) := by
  rw [convolve_eq, integral_id_map measurable_add.aemeasurable]
  refine (integral_add (hm.comp_fst ν) (hn.comp_snd μ)).trans ?_
  rw [integral_fun_fst id, integral_fun_snd id]; rfl

private theorem call (hm : Integrable id μ) (hn : Integrable id ν) (t) :
    Integrable (fun x => callPayoff ν (t-x)) μ ∧
    callPayoff (convolve μ ν) t = ∫ x, callPayoff ν (t-x) ∂μ := by
  have h : Integrable (fun p => max (p.1 + p.2 - t) 0) (μ.prod ν) :=
    (((hm.comp_fst ν).add (hn.comp_snd μ)).sub (integrable_const t)).sup (integrable_const 0)
  rw [convolve_eq, callPayoff_map measurable_add.aemeasurable, integral_prod _ h]
  have e (x) : callPayoff ν (t-x) = ∫ y, max (x+y-t) 0 ∂ν := by
    simp only [callPayoff, show ∀ y, y-(t-x) = x+y-t by intro; ring]
  simp_rw [e]
  exact ⟨h.integral_prod_left, trivial⟩

theorem call_sum {ι} [Fintype ι] (hm : Integrable id μ) (hn : Integrable id ν)
    {v : ι → Measure ℝ} [∀ i, IsFiniteMeasure (v i)]
    (hv : ∀ i, Integrable id (v i)) {p : ι → ℝ}
    (h : ∀ t, callPayoff ν t ≤ ∑ i, callPayoff (v i) (t-p i)) (t) :
    callPayoff (convolve μ ν) t ≤ ∑ i, callPayoff (convolve μ (v i)) (t-p i) := by
  rw [(call hm hn t).2]
  have c i := call hm (hv i) (t-p i)
  simp_rw [fun i => (c i).2]
  rw [← integral_finsetSum _ fun i _ => (c i).1]
  refine integral_mono (call hm hn t).1 (integrable_finsetSum _ fun i _ => (c i).1) fun x => ?_
  dsimp
  simpa only [sub_right_comm t x] using h (t-x)

open Set Filter

/-- Exact mean turns sweep dominance into equality of laws. -/
theorem exact_law (hm : Integrable id μ) (hn : Integrable id ν)
    (mass : μ.real univ = ν.real univ) (mean : (∫ x, x ∂μ) = ∫ x, x ∂ν)
    (h : ∀ x, μ.real (Ici x) ≤ ν.real (Ici x)) :
    μ = ν := by
  have ho := forall_real_Ici_le_iff_Ioi.mp h
  refine measure_ext_of_callPayoff hm hn fun t =>
    le_antisymm (callPayoff_le_of_real_Ioi_le hm hn ho t) ?_
  -- The call difference is monotone; take the left limit too.
  have k := (tendsto_callPayoff_add_atBot hn).sub (tendsto_callPayoff_add_atBot hm)
  rw [mean, sub_self] at k
  refine sub_nonpos.mp (ge_of_tendsto k ?_)
  filter_upwards [eventually_le_atBot t] with s hs
  have b := intervalIntegral.integral_mono (μ := volume) hs (antitone_real_Ioi μ).intervalIntegrable
    (antitone_real_Ioi ν).intervalIntegrable ho
  rw [← (callSecants_callPayoff hm).sub_eq_integral,
      ← (callSecants_callPayoff hn).sub_eq_integral] at b
  rw [mass]; linarith only [b]

/-- The constant term contributed by one cell near strike z at its own score
(gap zero), or above or below it. -/
def residual (μ : Measure ℝ) (z gap : ℝ) :=
  if 0 < gap then (∫ x, x ∂μ) - z * μ.real univ
  else if gap = 0 then callPayoff μ z else 0

open Topology

private theorem tail (hm : Integrable id μ) (z g : ℝ) :
    Tendsto (fun L => callPayoff μ (z-L*g) - L * (max g 0 * μ.real univ))
      atTop (𝓝 (residual μ z g)) := by
  unfold residual
  rcases lt_trichotomy g 0 with hg|rfl|hg
  · simp only [ite_eq_right hg.not_gt, ite_eq_right hg.ne, max_eq_right hg.le, zero_mul, mul_zero, sub_zero]
    have t : Tendsto (fun L => z-L*g) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop ((b-z)/(-g))] with L h
      linarith only [(div_le_iff₀ (neg_pos.mpr hg)).mp h]
    exact (tendsto_callPayoff_atTop hm).comp t
  · simp
  · simp only [ite_eq_left hg, max_eq_left hg.le]
    have t : Tendsto (fun L => z-L*g) atTop atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [eventually_ge_atTop ((z-b)/g)] with L h
      linarith only [(div_le_iff₀ hg).mp h]
    refine (((tendsto_callPayoff_add_atBot hm).comp t).sub_const _).congr fun L => ?_
    dsimp; ring

/-- Compare leading and constant terms of a large-price call bound.
This handles both the rank and the degree test, sw-slopes L2953–72
and L3002–55. -/
theorem expand {ι} [Fintype ι] {v : ι → Measure ℝ} [∀ i, IsFiniteMeasure (v i)]
    (hv : ∀ i, Integrable id (v i)) {g : ι → ℝ} {a b z : ℝ}
    (h : ∀ L : ℝ, 0 < L → L*a+b ≤ ∑ i, callPayoff (v i) (z-L*g i)) :
    let A := ∑ i, max (g i) 0 * (v i).real univ
    a ≤ A ∧ (a = A → b ≤ ∑ i, residual (v i) z (g i)) := by
  intro A
  let B := ∑ i, residual (v i) z (g i)
  have t := tendsto_finsetSum Finset.univ (fun i _ => tail (hv i) z (g i))
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at t
  change Tendsto (fun L => _ - L*A) _ (𝓝 B) at t
  constructor
  · by_contra! ha
    have e := t.eventually (gt_mem_nhds (lt_add_one B))
    obtain ⟨L, l, p, d⟩ := (e.and ((eventually_gt_atTop 0).and
      (eventually_gt_atTop ((B+1-b)/(a-A))))).exists
    change _ - L*A < B+1 at l
    linarith only [l, h L p, (div_lt_iff₀ (sub_pos.mpr ha)).mp d]
  · intro ha
    refine ge_of_tendsto t ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [← ha]
    linarith [h L hL]

end OAI.NumberTheory.Langlands.BlochKato.Warp
