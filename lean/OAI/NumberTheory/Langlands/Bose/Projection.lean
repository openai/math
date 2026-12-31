module

public import OAI.NumberTheory.Langlands.Bose.Mixture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaProjection
import OAI.NumberTheory.Langlands.Bose.Laplace
import Mathlib.Analysis.PSeries

/-! # Bose mixture: projection consistency, liquid domination and real density -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open Real ArithmeticIntersections.Measurements

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public theorem nu_map_unit (b) {v : E} (hv : ‖v‖ = 1) :
    Measure.map (fun z => ⟪v, z⟫) (nu E b) = nu ℝ b := by
  have : Nontrivial E := ⟨v, 0, norm_ne_zero_iff.mp (by simp [hv])⟩
  rw [nu_eq, nu_eq, mixMeasure_eq_map, mixMeasure_eq_map]
  exact map_gaussian_scale_mixture _ (by fun_prop) (fun _ _ => inner_smul_right _ _ _)
    (map_stdGaussian_inner_unit hv) _

public theorem liquid_mix [Nontrivial E] :
    Λ E = mixMeasure E (fun _ => √(2*π)) := by
  rw [Λ_eq_gaussian, mixMeasure_eq_map, withDensity_const,
    Measure.prod_smul_left, Measure.map_smul _ (by fun_prop)]

public theorem nu_le (b) : nu E b ≤ Λ E := by
  cases subsingleton_or_nontrivial E
  · simp [nu_of_subsingleton, Λ_zero_of_subsingleton]
  rw [liquid_mix, nu_eq]
  exact mixMeasure_mono fun _ _ => mixRate_le _

public theorem tendsto_nu {f : E → ℝ} (hf : Integrable f (Λ E)) :
    Tendsto (fun b => ∫ z, f z ∂nu E b) atTop (𝓝 (∫ z, f z ∂Λ E)) := by
  cases subsingleton_or_nontrivial E
  · simp [nu_of_subsingleton, Λ_zero_of_subsingleton]
  simp only [liquid_mix, nu_eq] at hf ⊢
  exact tendsto_mixMeasure measurable_mixRate measurable_const measurable_const
    (Eventually.of_forall fun _ _ _ => mixRate_le _) (fun _ _ => le_rfl)
    (fun s hs => mixRate_tendsto.comp (tendsto_id.atTop_mul_const hs)) hf

private theorem real_density {x : ℝ} (hx : x ≠ 0) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (mixRate s) * gaussKernel s x =
      ∑' k : ℕ, ENNReal.ofReal (k * exp (-(k : ℝ) * |x|)) := by
  let K (a s : ℝ) := ENNReal.ofReal
    (2 * (a / s^2) * exp (-(a^2) / (2*s^2) - |x|^2*s^2/2))
  have h (s : ℝ) (hs : 0 < s) : ENNReal.ofReal (mixRate s) * gaussKernel s x =
      ∑' k : ℕ, ENNReal.ofReal (k / √(2*π)) * K k s := by
    have hh := hasSum_mixRate hs
    rw [← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      hh.summable, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [K, gaussKernel, Real.norm_eq_abs, Module.finrank_self, pow_one]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [show (-(k:ℝ)^2 / (2*s^2) - |x|^2*s^2/2) =
      -(k:ℝ)^2 / (2*s^2) + -( |x|^2/2) * s^2 by ring, exp_add]
    congr 1; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi h, lintegral_tsum (by unfold K; fun_prop)]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases hk : k = 0
  · simp [hk]
  unfold K
  rw [Laplace.integral (by positivity) (abs_pos.mpr hx), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

public theorem nu_real_one :
    nu ℝ 1 = volume.withDensity fun x =>
      ∑' k : ℕ, ENNReal.ofReal (k * exp (-(k : ℝ) * |x|)) := by
  simp only [nu_eq, one_mul, mixMeasure_eq_map]
  rw [map_prod_stdGaussian]
  · refine withDensity_congr_ae ?_
    have hm := mixRate_mono.measurable
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by unfold gaussKernel; fun_prop)]
    exact real_density hx
  · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

public theorem lintegral_nu_real_one {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂nu ℝ 1 =
      ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (k * exp (-(k : ℝ) * |x|) * f x) := by
  rw [nu_real_one, lintegral_withDensity_eq_lintegral_mul _
    (Measurable.tsum (by fun_prop)) (by fun_prop),
    ← lintegral_tsum (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun _ => (ENNReal.ofReal_mul (by positivity)).symm

private theorem exp_moment {n : ℕ} (hn : n ≠ 0) {c k : ℝ} (hc : 0 ≤ c) (hk' : 0 ≤ k) :
    ∫⁻ x, ENNReal.ofReal (k * exp (-k*|x|) * (max (x-c) 0)^n) =
      ENNReal.ofReal (n.factorial * exp (-k*c) / k^n) := by
  obtain hk|rfl := hk'.lt_or_eq
  swap; · simp [hn]
  have h : (∫ x, k * exp (-k*|x|) * (max (x-c) 0)^n) = n.factorial * exp (-k*c) / k^n := by
    rw [← integral_add_right_eq_self _ c, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi 0)]
    · have he (x) (hx : x ∈ Ioi 0) : k * exp (-k*|x+c|) * (max (x+c-c) 0)^n =
          (k*exp (-k*c)) * (x^n * exp (-(k*x))) := by
        have := mem_Ioi.mp hx
        rw [abs_of_pos (by positivity), add_sub_cancel_right, max_eq_left this.le,
          mul_add, exp_add, neg_mul k x]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
      have hh := integral_rpow_mul_exp_neg_mul_Ioi (a := n+1) (by positivity) hk
      rw [Gamma_nat_eq_factorial] at hh
      simp only [add_sub_cancel_right, rpow_natCast] at hh
      rw [hh, rpow_add_one (by positivity), rpow_natCast, div_pow, one_pow]
      field_simp
    · intro x hx
      rw [add_sub_cancel_right, max_eq_right (not_lt.mp hx), zero_pow hn, mul_zero]
  rw [← h, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => by positivity)]
  by_contra hi
  rw [integral_undef hi] at h
  exact absurd h (ne_of_lt (by positivity))

private theorem moment {n : ℕ} (hn : n ≠ 0) {c L : ℝ} (hc : 0 ≤ c)
    (hs : HasSum (fun k : ℕ => n.factorial * exp (-(k:ℝ)*c) / (k:ℝ)^n) L) :
    ∫⁻ x, ENNReal.ofReal ((max (x-c) 0)^n) ∂nu ℝ 1 = ENNReal.ofReal L := by
  rw [lintegral_nu_real_one (by fun_prop), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  exact tsum_congr (fun _ => exp_moment hn hc (by positivity))

public theorem nu_call_real {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (max (x-c) 0) ∂nu ℝ 1 =
      ENNReal.ofReal (-log (1 - exp (-c))) := by
  conv_lhs => arg 2; ext x; rw [← pow_one (max _ (0:ℝ))]
  apply moment one_ne_zero hc.le
  have h : |exp (-c)| < 1 := by rw [abs_of_pos (by positivity), exp_lt_one_iff, neg_lt_zero]; exact hc
  rw [← hasSum_nat_add_iff' 1]
  simp only [neg_mul]
  simpa [neg_mul, ← exp_nat_mul] using hasSum_pow_div_log_of_abs_lt_one h

public def boseSecond : ℝ := ∑' k : ℕ, 2 / (k:ℝ)^2

private theorem hasSum_second : HasSum (fun k : ℕ => 2 / (k:ℝ)^2) boseSecond := by
  apply Summable.hasSum
  simp only [div_eq_mul_inv]
  exact (summable_nat_pow_inv.mpr (by decide)).mul_left _

public theorem boseSecond_pos : 0 < boseSecond :=
  hasSum_second.summable.tsum_pos (fun _ => by positivity) 1 (by norm_num)

public theorem nu_second_real :
    ∫⁻ x, ENNReal.ofReal ((max x 0)^2) ∂nu ℝ 1 = ENNReal.ofReal boseSecond := by
  simpa using moment (n := 2) (by decide) le_rfl (L := boseSecond) (by
    norm_num [Nat.factorial]
    exact hasSum_second)

end OAI.NumberTheory.Langlands.Bose
