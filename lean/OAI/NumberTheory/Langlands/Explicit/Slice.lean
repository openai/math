module

public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.BetaDefs
import OAI.NumberTheory.Langlands.Beta

/-!
# Prime coefficients by time atom slices

For a distribution on tests of positive time given by a boundedly tilted
measure with time marginal controlled by the basic explicit measure.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Explicit

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {time : X → ℝ}
  {f : X → ℂ} {A : ℝ≥0}

/-- Prime coefficients read from atoms in time. -/
@[expose] def weightedCoeff (μ : Measure X) (time : X → ℝ) (f : X → ℂ)
    (m : Nat.Primes × ℕ+) : ℂ :=
  (∫ x in time ⁻¹' {primeTime m}, f x ∂μ) / primeWeight m

lemma norm_weightedCoeff_le (ht : Measurable time)
    (hm : (μ.map time).restrict (Ioi 0) ≤ A • betaMeasure univ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (m : Nat.Primes × ℕ+) :
    ‖weightedCoeff μ time f m‖ ≤ C * A := by
  have h := hm {primeTime m}
  rw [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_Ioi.mpr (primeTime_pos m))),
    Measure.map_apply ht (measurableSet_singleton _), Measure.smul_apply,
    betaMeasure_singleton, primeMeasure_primeTime_of_mem (mem_univ _),
    ENNReal.smul_def, smul_eq_mul] at h
  have hl : (A : ℝ≥0∞) * ENNReal.ofReal (primeWeight m) < ⊤ := by finiteness
  rw [weightedCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (primeWeight_pos m).le,
    div_le_iff₀ (primeWeight_pos m), mul_assoc]
  refine (norm_setIntegral_le_of_norm_le_const_ae (h.trans_lt hl)
    (ae_restrict_of_ae hf)).trans (mul_le_mul_of_nonneg_left ?_ hc)
  simpa [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (primeWeight_pos m).le] using ENNReal.toReal_mono hl.ne h

private lemma sum_atoms (ht : Measurable time) {h : ℝ → ℂ}
    (hi : Integrable (fun x => h (time x) * f x) μ) :
    ∑' m, (primeWeight m : ℂ) * weightedCoeff μ time f m * h (primeTime m) =
      ∫ x in time ⁻¹' range primeTime, h (time x) * f x ∂μ := by
  rw [range_eq_iUnion, preimage_iUnion, integral_iUnion (fun _ =>
    ht (measurableSet_singleton _)) (by
      intro m n hne
      exact (disjoint_singleton.mpr (primeTime_injective.ne hne)).preimage _) hi.integrableOn]
  apply tsum_congr
  intro m
  have hp : (primeWeight m : ℂ) ≠ 0 := by exact_mod_cast (primeWeight_pos m).ne'
  rw [weightedCoeff, mul_div_cancel₀ _ hp, mul_comm, ← integral_const_mul]
  exact setIntegral_congr_fun (ht (measurableSet_singleton _)) (fun x hx =>
    by rw [show time x = _ from hx])

private lemma remainder (ν : Measure ℝ)
    (hm : ν.restrict (Ioi 0) ≤ A • betaMeasure univ)
    {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Ioi 0) :
    ν.restrict (range primeTime)ᶜ s ≤ A • archMeasure (1/2) s := by
  let t := s ∩ (range primeTime)ᶜ
  have ht := hs.inter (countable_range primeTime).measurableSet.compl
  have hz : primeMeasure univ t = 0 := by
    rw [← compl_compl t, ← mem_ae_iff]
    exact primeMeasure_ae_iff.mpr fun m h => h.2 (mem_range_self _)
  rw [Measure.restrict_apply hs]
  have h := hm t
  rw [Measure.restrict_apply ht,
    inter_eq_left.mpr (inter_subset_left.trans hs'), Measure.smul_apply, betaMeasure,
    Measure.add_apply, hz, add_zero] at h
  exact h.trans (by rw [ENNReal.smul_def, ENNReal.smul_def]
                    exact mul_le_mul_right (measure_mono inter_subset_left) _)

theorem hasPrimeCoeffs_weightedCoeff {E : (ℝ → ℂ) → ℂ}
    (ht : Measurable time)
    (hm : (μ.map time).restrict (Ioi 0) ≤ A • betaMeasure univ)
    {C : ℝ} (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (he : ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      Integrable (fun x => h (time x) * f x) μ ∧ E h = ∫ x, h (time x) * f x ∂μ) :
    HasPrimeCoeffs E (weightedCoeff μ time f) := by
  let ν := (μ.map time).restrict (range primeTime)ᶜ
  have htail (x) (hx : 0 < x) : ν (Ici x) < ⊤ :=
    (remainder _ hm measurableSet_Ici (Ici_subset_Ioi.mpr hx)).trans_lt (by
      rw [ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top (by finiteness) (archMeasure_Ici_lt_top (by norm_num) hx))
  refine ⟨C.toNNReal • ν, ?_, ?_, ?_⟩
  · intro x hx
    have : ν {x} = 0 :=
      nonpos_iff_eq_zero.mp ((remainder _ hm (measurableSet_singleton _)
        (singleton_subset_iff.mpr hx)).trans (by simp))
    simp [this]
  · intro x hx
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top (by finiteness) (htail x hx)
  intro h hs hc hp
  have hi : Integrable h ν := by
    rw [← integrableOn_iff_integrable_of_support_subset
      (subset_closure : _ ⊆ tsupport h)]
    change IntegrableOn h (tsupport h) ν
    rcases (tsupport h).eq_empty_or_nonempty with hz|hz
    · simp [hz]
    obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hz continuousOn_id
    have : IsFiniteMeasure (ν.restrict (tsupport h)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono (show tsupport h ⊆ Ici x from fun _ hy => hmin hy)).trans_lt
            (htail x (hp hx))⟩
    exact hs.continuous.integrable_of_hasCompactSupport hc
  have hb := (countable_range primeTime).measurableSet
  have hn : ν = (μ.restrict (time ⁻¹' range primeTime)ᶜ).map time :=
    Measure.restrict_map ht hb.compl
  rw [hn, integrable_map_measure hs.continuous.aestronglyMeasurable ht.aemeasurable] at hi
  obtain ⟨hiF, he'⟩ := he h hs hc hp
  rw [he', sum_atoms ht hiF, ← integral_add_compl (ht hb) hiF, add_sub_cancel_left,
    integral_smul_nnreal_measure, hn,
    integral_map ht.aemeasurable hs.continuous.norm.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [ae_restrict_of_ae hf] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hx.trans (Real.le_coe_toNNReal C)) (norm_nonneg _)

end OAI.NumberTheory.Langlands.Explicit
