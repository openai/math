module

public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency

/-! Stability of frequency bounds under addition and shifts. -/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

/-- The logarithmic weight is bounded below. -/
lemma half_le_log_weight (t : ℝ) : 1/2 ≤ Real.log (2 + |t|) := by
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right (abs_nonneg t)))
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma log_weight_subadd (s t : ℝ) :
    Real.log (2 + |s + t|) ≤ Real.log (2 + |s|) + Real.log (2 + |t|) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  nlinarith [abs_nonneg s, abs_nonneg t, abs_add_le s t]

lemma log_weight_add (s t : ℝ) :
    Real.log (2 + |s + t|) ≤ 4 * Real.log (2 + |s|) * Real.log (2 + |t|) := by
  apply (log_weight_subadd s t).trans
  nlinarith [half_le_log_weight s, half_le_log_weight t]

namespace FrequencyBound

variable {μ ν : Measure ℝ}

lemma zero : FrequencyBound 0 :=
  ⟨⟨0, le_rfl, by simp⟩, by simp⟩

lemma add (hμ : FrequencyBound μ) (hν : FrequencyBound ν) :
    FrequencyBound (μ + ν) where
  growth := by
    obtain ⟨C, hC, hc⟩ := hμ.growth
    obtain ⟨D, hD, hd⟩ := hν.growth
    refine ⟨C + D, add_nonneg hC hD, fun t => ?_⟩
    have hl : 0 ≤ Real.log (2 + |t|) := by linarith [half_le_log_weight t]
    rw [Measure.add_apply, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hc t) (hd t)
  lower t ht := by
    rw [Measure.add_apply]
    rw [Measure.support_add] at ht
    rcases ht with ht|ht
    · exact (hμ.lower _ ht).trans le_self_add
    · exact (hν.lower _ ht).trans le_add_self

lemma map_sub (hμ : FrequencyBound μ) (t : ℝ) :
    FrequencyBound (μ.map (· - t)) where
  growth := by
    obtain ⟨C, hC, hc⟩ := hμ.growth
    have hl : 0 ≤ Real.log (2 + |t|) := by linarith [half_le_log_weight t]
    refine ⟨C * 4 * Real.log (2 + |t|), by positivity, fun s => ?_⟩
    have he : (· - t) ⁻¹' Icc (s-1) (s+1) = Icc (s+t-1) (s+t+1) := by
      ext
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc, he]
    apply (hc _).trans
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (log_weight_add s t) hC).trans_eq (by ring)
  lower s hs := by
    have e : (· - t) ⁻¹' {s} = {s+t} := by
      ext
      exact sub_eq_iff_eq_add
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton s), e]
    apply hμ.lower
    rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq] at hs ⊢
    intro U hsU hU
    have hv : IsOpen ((· + t) ⁻¹' U) := hU.preimage (by fun_prop)
    have hp := hs _ hsU hv
    have he : (· - t) ⁻¹' ((· + t) ⁻¹' U) = U := by ext; simp
    rwa [Measure.map_apply (by fun_prop) hv.measurableSet, he] at hp

end FrequencyBound
end OAI.NumberTheory.Langlands
