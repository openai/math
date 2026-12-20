module

public import OAI.NumberTheory.BSD.C07.Separator.Bill
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Passing a coarea cost estimate to a limit in measure. -/

namespace OAI.NumberTheory.BSD.Separator

open MeasureTheory Filter Set Topology
open scoped ENNReal symmDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

public theorem level_convergence {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hg : AEMeasurable g μ) (ht : TendstoInMeasure μ f l g) {t : ℝ}
    (hz : μ {x | g x = t} = 0) :
    Tendsto (fun i => μ ({x | t < f i x} ∆ {x | t < g x})) l (𝓝 0) := by
  let s (r : ℝ) := {x | dist (g x) t < r}
  have hz' : μ (⋂ r > 0, s r) = 0 := by
    refine measure_mono_null ?_ hz
    intro x hx
    by_contra! hne
    have hr : 0 < dist (g x) t := dist_pos.mpr hne
    exact lt_irrefl _ (show dist (g x) t < _ from mem_iInter₂.mp hx _ hr)
  have lim : Tendsto (μ ∘ s) (𝓝[>] 0) (𝓝 0) := by
    rw [← hz']
    exact tendsto_measure_biInter_gt
      (fun _ _ => (hg.dist aemeasurable_const).nullMeasurable measurableSet_Iio)
      (fun _ _ _ h _ hx => lt_of_lt_of_le hx h)
      ⟨1, one_pos, measure_ne_top _ _⟩
  refine tendsto_order.2 ⟨fun _ h => (not_lt_bot h).elim, fun ε hε => ?_⟩
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and (lim.eventually (gt_mem_nhds hε))).exists
  have h' := (tendstoInMeasure_iff_dist.mp ht r hr).add_const (μ (s r))
  filter_upwards [h'.eventually (gt_mem_nhds (show 0 + μ (s r) < ε by rwa [zero_add]))]
    with i hi
  refine lt_of_le_of_lt (le_trans (measure_mono ?_) (measure_union_le _ _)) hi
  intro x hx
  simp only [mem_symmDiff, mem_union, mem_ofPred_eq, s, Real.dist_eq] at hx ⊢
  rw [abs_lt]
  by_cases hb : r ≤ |f i x - g x|
  · exact Or.inl hb
  right
  have := abs_lt.mp (not_le.mp hb)
  rcases hx with h | h <;> constructor <;> linarith

/-- There is a level inside the gap interval in the closure of a cheap sublevel. -/
public theorem limit_level {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {c : Set Ω → ℝ≥0∞}
    {a b : ℝ} {C D : ℝ≥0∞}
    (hg : AEMeasurable g μ) (ht : TendstoInMeasure μ f atTop g)
    (hc : ∃ᶠ n in atTop, Bill (volume.restrict (Ioo a b)) (fun t => c {x | t < f n x}) C)
    (hd : C < D * ENNReal.ofReal (b-a)) :
    ∃ t ∈ Ioo a b, ∃ s : ℕ → Set Ω,
      (∀ n, c (s n) < D) ∧ Tendsto (fun n => μ (s n ∆ {x | t < g x})) atTop (𝓝 0) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), μ {x | g x = t} ≤ 0 := by
    rw [ae_iff]
    simp only [not_le]
    exact (Measure.countable_meas_level_set_pos₀ hg.nullMeasurable).measure_zero _
  obtain ⟨t, ⟨ht',hz⟩, hf⟩ :=
    Bill.select hc (by simpa using hd)
      ((ae_restrict_mem measurableSet_Ioo).and hae)
  choose k hk hk' using frequently_atTop.mp hf
  refine ⟨t, ht', _, hk', ?_⟩
  exact (level_convergence hg ht (le_bot_iff.mp hz)).comp (tendsto_atTop_mono hk tendsto_id)

end OAI.NumberTheory.BSD.Separator
