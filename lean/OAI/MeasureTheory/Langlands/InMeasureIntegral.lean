module

public import OAI.MeasureTheory.Langlands.InMeasureFilter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convergence in measure and of integrals (varying measures)
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OAI.MeasureTheory.Langlands.inMeasureFilter

variable {α β : Type*} [MeasurableSpace β]

private theorem integral_le {μ : Measure β} [IsFiniteMeasure μ]
    {f : β → ℝ} (hf : Integrable f μ) {B : ℝ}
    (h : ∀ᵐ y ∂μ, f y ≤ B) {δ : ℝ} (hd : 0 ≤ δ) :
    ∫ y, f y ∂μ ≤ μ.real Set.univ * δ + μ.real {y | ¬ f y ≤ δ} * B := by
  let s := {y | ¬ f y ≤ δ}
  let t := toMeasurable μ s
  have ht : MeasurableSet t := measurableSet_toMeasurable ..
  have hi : Integrable (t.indicator (fun _ => B)) μ :=
    (integrable_const B).indicator ht
  calc
    _ ≤ ∫ y, δ + t.indicator (fun _ => B) y ∂μ := by
      refine integral_mono_ae hf ((integrable_const δ).add hi) ?_
      filter_upwards [h] with y hy
      change _ ≤ δ + _
      by_cases hyt : y ∈ t
      · rw [Set.indicator_of_mem hyt]
        exact hy.trans (le_add_of_nonneg_left hd)
      · rw [Set.indicator_of_notMem hyt, add_zero]
        by_contra hz
        exact hyt (subset_toMeasurable μ s hz)
    _ = _ := by
      rw [integral_add (integrable_const _) hi, integral_const, integral_indicator ht,
        setIntegral_const]
      simp only [smul_eq_mul, measureReal_def, t, s, measure_toMeasurable]

variable {l : Filter α} {μ : α → Measure β} [∀ x, IsFiniteMeasure (μ x)]
variable {f : α × β → ℝ}

theorem integral_upper
    (hf : ∀ᶠ x in l, Integrable (fun y => f (x,y)) (μ x))
    (hm : ∃ C, 0 < C ∧ ∀ᶠ x in l, (μ x).real Set.univ ≤ C)
    {B : ℝ} (hb : ∀ᶠ x in l, ∀ᵐ y ∂μ x, f (x,y) ≤ B)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in inMeasureFilter l μ, f i ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∫ y, f (x,y) ∂μ x ≤ ε := by
  obtain ⟨C,hC,hm⟩ := hm
  let δ := (ε/2)/C
  have hd := div_pos (half_pos hε) hC
  have hn : Tendsto (fun x => (μ x).real {y | ¬ f (x,y) ≤ δ}) l (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr
      (eventually_iff.mp (h δ hd))
  have hn' := hn.mul_const B
  rw [zero_mul] at hn'
  filter_upwards [hf, hm, hb, hn'.eventually (ge_mem_nhds (half_pos hε))]
    with x hi hm' hb' hn''
  refine (integral_le hi hb' hd.le).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hm' hd.le) hn'').trans ?_)
  rw [mul_div_cancel₀ _ hC.ne', add_halves]

theorem markov
    (hf : ∀ᶠ x in l, Integrable (fun y => f (x,y)) (μ x))
    (hp : ∀ᶠ x in l, ∀ᵐ y ∂μ x, 0 ≤ f (x,y))
    (h : Tendsto (fun x => ∫ y, f (x,y) ∂μ x) l (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in inMeasureFilter l μ, f i < δ := by
  rw [eventually_iff]
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  have h' := h.div_const δ
  rw [zero_div] at h'
  refine squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_ h'
  filter_upwards [hf, hp] with x hi hp'
  simp only [not_lt, le_div_iff₀' hd]
  exact mul_meas_ge_le_integral_of_nonneg hp' hi δ

omit [∀ x, IsFiniteMeasure (μ x)] in
theorem eventually_of_ae {p : α × β → Prop}
    (h : ∀ᶠ x in l, ∀ᵐ y ∂μ x, p (x,y)) :
    ∀ᶠ i in inMeasureFilter l μ, p i :=
  eventually_iff.mpr (tendsto_const_nhds.congr' (h.mono fun _ h => (ae_iff.mp h).symm))

theorem tendsto_zero
    (hf : ∀ᶠ x in l, Integrable (fun y => f (x,y)) (μ x))
    (hp : ∀ᶠ x in l, ∀ᵐ y ∂μ x, 0 ≤ f (x,y))
    (h : Tendsto (fun x => ∫ y, f (x,y) ∂μ x) l (𝓝 0)) :
    Tendsto f (inMeasureFilter l μ) (𝓝 0) :=
  tendsto_order.mpr
    ⟨fun _ ha => (eventually_of_ae (p := fun i => 0 ≤ f i) hp).mono fun _ hi => ha.trans_le hi,
      fun _ hb => markov hf hp h hb⟩

end OAI.MeasureTheory.Langlands.inMeasureFilter
