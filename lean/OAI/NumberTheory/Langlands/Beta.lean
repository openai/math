module

public import OAI.NumberTheory.Langlands.PrimeMeasure
public import OAI.NumberTheory.Langlands.ArchMeasure

/-!
# Beta measure estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


variable (S : Set Nat.Primes)

instance : SigmaFinite (betaMeasure S) := by unfold betaMeasure; infer_instance

lemma betaMeasure_ae_pos :
    ∀ᵐ x ∂betaMeasure S, 0 < x :=
  ae_add_measure_iff.mpr ⟨archMeasure_ae_pos _, primeMeasure_ae_pos _⟩

lemma betaMeasure_add_prime_compl :
    betaMeasure S + primeMeasure Sᶜ = betaMeasure univ := by
  rw [betaMeasure, add_assoc, primeMeasure_add_compl, betaMeasure]

lemma betaMeasure_singleton (x : ℝ) :
    betaMeasure S {x} = primeMeasure S {x} := by
  simp [betaMeasure]

variable {S}

lemma IsSparse.integrable_beta_pow (hs : IsSparse S) (n : ℕ) :
    Integrable (fun x ↦ x^(n+1)) (betaMeasure S) :=
  (integrable_arch_pow (by norm_num) n).add_measure (hs.integrable_prime_pow _)

lemma IsSparse.integrable_beta_id (hs : IsSparse S) :
    Integrable (fun x ↦ x) (betaMeasure S) := by
  simpa using hs.integrable_beta_pow 0

lemma IsSparse.betaMeasure_Ici_lt_top (hs : IsSparse S) {a : ℝ} (ha : 0 < a) :
    betaMeasure S (Ici a) < ⊤ :=
  hs.integrable_beta_id.measure_ge_lt_top ha

lemma IsSparse.integrable_beta_min (hs : IsSparse S) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) :
    Integrable (fun x ↦ min (T*x) C) (betaMeasure S) := by
  refine (hs.integrable_beta_id.const_mul T).mono' (by fun_prop) ?_
  filter_upwards [betaMeasure_ae_pos S] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact min_le_left ..

lemma integral_beta_min_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set Nat.Primes, IsSparse S → ∀ T : ℝ, 0 ≤ T →
      (∫ x, min (T*x) 2 ∂betaMeasure S) ≤
        C * (Real.log (2+T) + ∑' p : S, primeWeight (p,1)) := by
  obtain ⟨A, hA, ha⟩ := integral_arch_min_bound (by norm_num : 0 < (1:ℝ)/2)
  obtain ⟨B, hB, hb⟩ := primeWeight_tsum_control
  refine ⟨max A (B*2), hA.trans_le (le_max_left ..), fun S hs T hT ↦ ?_⟩
  have hi := hs.integrable_beta_min hT (by norm_num : (0:ℝ) ≤ 2)
  rw [betaMeasure, integrable_add_measure] at hi
  rw [betaMeasure, integral_add_measure hi.1 hi.2, mul_add]
  apply add_le_add
  · exact (ha T hT).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.log_nonneg (by linarith)))
  have := hs.finite_primeMeasure
  have h2 := integrable_const (μ := primeMeasure S) (2:ℝ)
  apply (integral_mono hi.2 h2 (fun x ↦ min_le_right ..)).trans
  rw [integral_primeMeasure h2]
  simp_rw [smul_eq_mul, tsum_mul_right]
  refine (mul_le_mul_of_nonneg_right (hb S hs.summable_primeWeight_first).2
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right ..)
    (tsum_nonneg fun _ ↦ (primeWeight_pos _).le)

lemma IsSparse.integral_beta_min_bound (hs : IsSparse S) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      (∫ x, min (T*x) 2 ∂betaMeasure S) ≤ C * Real.log (2+T) := by
  obtain ⟨C, hC, h⟩ := integral_beta_min_uniform
  let E := ∑' p : S, primeWeight (p,1)
  have he : 0 ≤ E := tsum_nonneg fun _ ↦ (primeWeight_pos _).le
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (1+E/Real.log 2), by positivity, fun T hT ↦ (h S hs T hT).trans ?_⟩
  rw [mul_assoc, add_mul, one_mul]
  gcongr
  change E ≤ _
  calc
    _ = E/Real.log 2 * Real.log 2 := by field_simp
    _ ≤ _ := by gcongr; linarith

end OAI.NumberTheory.Langlands
