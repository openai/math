module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
import OAI.NumberTheory.Langlands.TimeGroup.LogTail.LogTailIntegral
import OAI.NumberTheory.Langlands.TimeGroup.BoxLie
import OAI.NumberTheory.Langlands.LieInstance

/-!
# A radial toll about the identity and its logarithmic budget
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open scoped NNReal


open Set TimeGroup _root_.MeasureTheory Real

-- The largest function ≤1 and ≤2eᴸr in each exp box of radius r.
variable {G : Type} [Group G] [TopologicalSpace G]

private def values (L : ℝ) (z : TimeGroup G) : Set ℝ :=
  insert 1 ((fun r ↦ 2 * exp L * r) '' {r | z ∈ expBox r})

@[no_expose] def radial (L : ℝ) (z : TimeGroup G) : ℝ := sInf (values L z)

private lemma val_pos (L : ℝ) (z : TimeGroup G) : 0 ∈ lowerBounds (values L z) := by
  rintro x (rfl|⟨r,h,rfl⟩)
  · norm_num
  · exact mul_nonneg (by positivity) ((abs_nonneg _).trans h.1)

lemma radial_nonneg (L : ℝ) (z : TimeGroup G) : 0 ≤ radial L z :=
  le_csInf ⟨_, Or.inl rfl⟩ (val_pos ..)

lemma radial_le (L : ℝ) (z : TimeGroup G) : radial L z ≤ 1 :=
  csInf_le ⟨0, val_pos ..⟩ (Or.inl rfl)

lemma radial_box (L : ℝ) {r : ℝ} {z : TimeGroup G} (hz : z ∈ expBox r) :
    radial L z ≤ 2 * exp L * r :=
  csInf_le ⟨0, val_pos ..⟩ (Or.inr ⟨r,hz,rfl⟩)

lemma le_mul_radial {a b L : ℝ} (hb : 0 ≤ b) (h : a ≤ b) {z : TimeGroup G}
    (hh : ∀ r, z ∈ expBox r → a ≤ b * (2 * exp L * r)) :
    a ≤ b * radial L z := by
  obtain rfl|hp := hb.eq_or_lt
  · simpa using h
  apply (div_le_iff₀' hp).mp
  refine le_csInf ⟨1,Or.inl rfl⟩ ?_
  rintro _ (rfl|⟨r,hr,rfl⟩)
  · exact (div_le_one hp).mpr h
  · exact (div_le_iff₀' hp).mpr (hh r hr)

variable [IsCompactLie G]

lemma radial_one (L : ℝ) : radial L (1 : TimeGroup G) = 0 :=
  le_antisymm (by simpa using radial_box L (one_mem_expBox (G := G) le_rfl)) (radial_nonneg ..)

lemma radial_conj (L : ℝ) (a z : TimeGroup G) :
    radial L (a*z*a⁻¹) = radial L z := by
  simp [radial, values, conj_mem_expBox]

variable [MeasurableSpace G] [BorelSpace G]

@[fun_prop] lemma radial_meas (L : ℝ) : Measurable (radial (G := G) L) := by
  refine measurable_of_Ioi (fun t ↦ IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr ?_))
  intro z hz
  obtain ⟨u,hu,hu'⟩ := exists_between (show t < radial L z from hz)
  let r := u / (2 * exp L)
  have hr : 2 * exp L * r = u := mul_div_cancel₀ _ (by positivity)
  have hout : z ∉ expBox r := fun h ↦ not_le.mpr hu' ((radial_box L h).trans_eq hr)
  apply Filter.mem_of_superset ((isClosed_expBox (G := G) r).isOpen_compl.mem_nhds hout)
  intro y hy
  change t < radial L y
  refine hu.trans_le (le_csInf ⟨1,Or.inl rfl⟩ ?_)
  rintro _ (rfl|⟨s,hs,rfl⟩)
  · exact hu'.le.trans (radial_le ..)
  · rw [← hr]
    exact mul_le_mul_of_nonneg_left
      (le_of_not_ge fun h ↦ hy (expBox_mono h hs)) (by positivity)

lemma radial_cost {μ : Measure (TimeGroup G)} (h : LogTail μ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∫⁻ z in {z | |z.1.toAdd| ≤ T}, ENNReal.ofReal (radial L z) ∂μ) ≤
        ENNReal.ofReal (C * L) := by
  obtain ⟨C,hc,b⟩ := h.log_bound T
  refine ⟨5*C,by positivity,fun L hl ↦ ?_⟩
  let s := {z : TimeGroup G | |z.1.toAdd| ≤ T}
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  have e : 1 ≤ 2 * exp L := by linarith [add_one_le_exp L]
  rw [← lintegral_indicator hs, ← Function.comp_def ENNReal.ofReal,
    indicator_comp_of_zero (by simp), Function.comp_def]
  have hm z : s.indicator (radial L) z ≤ radial L z := by
    by_cases h : z ∈ s <;> simp [h, radial_nonneg]
  apply (b (s.indicator (radial L)) (by norm_num) e
    (((radial_meas _).indicator hs).aemeasurable)
    (fun _ ↦ indicator_nonneg (fun _ _ ↦ radial_nonneg ..) _)
    (fun _ ↦ (hm _).trans (radial_le ..))
    (fun z hz ↦ indicator_of_notMem (show z ∉ s from not_le.mpr hz) _) ?_).trans
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_one, div_one, log_mul (by norm_num) (by positivity),
      log_mul (by positivity) (by positivity), log_exp]
    have hlo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith
  · intro r _ z hz
    exact (hm _).trans (radial_box _ hz)

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
