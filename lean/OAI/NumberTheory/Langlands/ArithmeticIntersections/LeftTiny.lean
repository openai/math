module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LeftNull
import OAI.Analysis.Langlands.SchwartzDensity
import OAI.Analysis.Langlands.AngularSchwartzTransform
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Tiny spectral-energy left profiles
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands
open _root_.MeasureTheory Filter
open Real
open scoped SchwartzMap Topology ContDiff

private lemma continuous_sq (μ : Measure ℝ) [μ.HasTemperateGrowth] :
    Continuous (fun f : 𝓢(ℝ,ℂ) => ∫⁻ t, ENNReal.ofReal (‖f t‖^2) ∂μ) := by
  refine Continuous.congr (ENNReal.continuous_ofReal.comp ((SchwartzMap.toLpCLM ℝ ℂ 2 μ).continuous.norm.pow 2))
    (fun f => ?_)
  change ENNReal.ofReal (‖f.toLp 2 μ‖^2) = _
  rw [ENNReal.ofReal_pow (norm_nonneg _), SchwartzMap.norm_toLp,
    ENNReal.ofReal_toReal (f.memLp 2 μ).ne]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num)
    (f.memLp 2 μ).aestronglyMeasurable)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

private lemma continuous_energy (hs : IsSpectrum S h) :
    Continuous (fun f : 𝓢(ℝ,ℝ) => modeEnergy S h (fun z => f z.1.toAdd)) := by
  let c : 𝓢(ℝ,ℝ) →L[ℝ] 𝓢(ℝ,ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM
  have := (hs.pair 1).growth.hasTemperateGrowth_log
  refine Continuous.congr ((ENNReal.continuous_const_mul (a := ENNReal.ofReal (1 / (4 * π)))
    ENNReal.ofReal_ne_top).comp ((continuous_sq (modeMeasure S h 1)).comp
      (angFTCLM.continuous.comp c.continuous))) (fun f => ?_)
  exact (spectralEnergy_scalar (modeMeasure S h) (c f).integrable).symm

private lemma weighted {F : ℝ → ℝ}
    (hb : ∃ C : ℝ, ∀ x : ℝ, |F x| ≤ C * exp (-(3/2*|x|))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |exp (-x/2) * F x| ≤ C := by
  obtain ⟨C, h⟩ := hb
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  rw [abs_mul, abs_exp]
  refine (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
      (by linarith [neg_le_abs x, abs_nonneg x])))

/-- Compact approximants of a strictly positive (up to its right endpoint)
profile, with arbitrarily small spectral energy. -/
public theorem IsSpectrum.left_tiny_lip (hs : IsSpectrum S h) (δ : ℝ) :
    ∃ (u : ℝ → ℝ) (v : ℕ → ℝ → ℝ) (C : ℝ), (∃ K, LipschitzWith K u) ∧ Continuous u ∧ (∀ x < δ, 0 < u x) ∧
      (∀ x, δ ≤ x → u x = 0) ∧ (∀ x, u x ≤ C) ∧
      Integrable u ∧ Integrable (fun x => exp x * u x) ∧
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
        0 ≤ v n ∧ v n ≤ u ∧ ∀ x : ℝ, |x| ≤ n → v n x = u x) ∧
      Tendsto (fun n => modeEnergy S h (fun z =>
        exp (z.1.toAdd / 2) * v n z.1.toAdd)) atTop (𝓝 0) := by
  obtain ⟨F,hp,hz,hi,hb,hf⟩ := exists_left_null δ
  have nn x : 0 ≤ F x := (lt_or_ge x δ).elim (fun hx => (hp x hx).le) (fun hx => (hz x hx).ge)
  let u x := exp (-x/2) * F x
  have un x : 0 ≤ u x := mul_nonneg (exp_pos _).le (nn x)
  have ud : ContDiff ℝ ∞ u := (by fun_prop : ContDiff ℝ ∞ (fun x => exp (-x/2))).mul (F.smooth _)
  obtain ⟨C, c, hC⟩ := weighted (F := F) (by simpa using hb 0)
  obtain ⟨D, d, hD⟩ := weighted (F := deriv F) (by simpa using hb 1)
  have b x : u x ≤ exp (|x|/2) * F x :=
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [neg_le_abs x])) (nn x)
  refine ⟨u, fun n x => schwartzCutoff n x * u x, C, ?_, ud.continuous,
    fun x hx => mul_pos (exp_pos _) (hp x hx), fun x hx => by simp [u,hz x hx],
    fun x => ?_, ?_, ?_, fun n => ?_, ?_⟩
  · refine ⟨⟨C/2 + D, by positivity⟩, lipschitzWith_of_nnnorm_deriv_le
      (ud.differentiable (by simp)) (fun x => ?_)⟩
    have hf' := (F.smooth 1).differentiable (by simp) x
    have hder := ((hasDerivAt_id' x).neg.div_const 2).exp.mul hf'.hasDerivAt
    change |deriv u x| ≤ C/2 + D
    change HasDerivAt u _ _ at hder
    rw [hder.deriv]
    refine (abs_add_le ..).trans (add_le_add ?_ (hD x))
    change |exp (-x/2) * (-1 / 2) * F x| ≤ C/2
    rw [mul_right_comm, abs_mul, abs_div, abs_neg, abs_one, show |(2:ℝ)| = 2 by norm_num,
      ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hC x) (by norm_num)
  · exact (le_abs_self _).trans (hC x)
  · exact hi.mono' ud.continuous.aestronglyMeasurable (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (un x)).trans_le (b x))
  · refine hi.mono' (continuous_exp.mul ud.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (un _))]
    unfold u
    rw [← mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [le_abs_self x])) (nn x)
  · exact ⟨(schwartzCutoff_contDiff n).mul ud, (schwartzCutoff_hasCompactSupport n).mul_right,
      fun x => mul_nonneg (schwartzCutoff_nonneg ..) (un x),
      fun x => mul_le_of_le_one_left (un x) (schwartzCutoff_le_one ..),
      fun x hx => by dsimp only; rw [schwartzCutoff_eq_one n x (by rw [Real.norm_eq_abs]; linarith),one_mul]⟩
  · have e : modeEnergy S h (fun z => F z.1.toAdd) = 0 := by
      have fi : Integrable (fun x => (F x : ℂ)) := F.integrable.ofReal
      refine (spectralEnergy_scalar (modeMeasure S h) fi).trans ?_
      rw [hs.modeMeasure_one]
      apply mul_eq_zero_of_right
      rw [← lintegral_zero (μ := spectralMeasure S 1 1)]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.support_mem_ae] with t ht
      simp [hf _ (hs.scalar.zeros t ht)]
    rw [← e]
    refine ((continuous_energy hs).continuousAt.tendsto.comp (tendsto_cutoffTest F)).congr
      (fun n => congrArg (modeEnergy S h) (funext fun z => ?_))
    let x := z.1.toAdd
    change schwartzCutoff n x * F x = exp (x/2) * (schwartzCutoff n x * u x)
    rw [mul_left_comm (exp _) _ (u x)]
    unfold u
    rw [← mul_assoc (exp _), ← exp_add, neg_div, add_neg_cancel, exp_zero, one_mul]

public theorem IsSpectrum.left_tiny (hs : IsSpectrum S h) (δ : ℝ) :
    ∃ (u : ℝ → ℝ) (v : ℕ → ℝ → ℝ) (C : ℝ), Continuous u ∧ (∀ x < δ, 0 < u x) ∧
      (∀ x, δ ≤ x → u x = 0) ∧ (∀ x, u x ≤ C) ∧
      Integrable u ∧ Integrable (fun x => exp x * u x) ∧
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
        0 ≤ v n ∧ v n ≤ u ∧ ∀ x : ℝ, |x| ≤ n → v n x = u x) ∧
      Tendsto (fun n => modeEnergy S h (fun z =>
        exp (z.1.toAdd / 2) * v n z.1.toAdd)) atTop (𝓝 0) := by
  obtain ⟨u,v,C,_,h⟩ := hs.left_tiny_lip δ
  exact ⟨u,v,C,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections

/-!
# Logarithmic local count from mass bounds
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Real

private noncomputable def weight (t u : ℝ) : ℝ := (1+(u-t)^2)⁻¹

private lemma nonneg (t u : ℝ) : 0 ≤ weight t u := by unfold weight; positivity

private lemma basic (μ : Measure ℝ) (hg : HasUnitBound μ (fun t => log (2 + |t|))) :
    ∃ C : ℝ, ∀ t, Integrable (weight t) μ ∧
      ∫ u, weight t u ∂μ ≤ C * log (2 + |t|) := by
  obtain ⟨c,hc,h⟩ := hg
  obtain ⟨K,_,hk⟩ := integral_bound_neg_rpow_log (show (1:ℝ) < 2 by norm_num)
  refine ⟨2 * (K*c), fun t => ?_⟩
  obtain ⟨hi,hb⟩ := hk μ 0 c le_rfl hc (fun t => by simpa using h t) t
  have bound u : weight t u ≤ 2 * (1 + |u-t|)^(-(2:ℝ)) := by
    rw [rpow_neg (by positivity), rpow_two, weight]
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (1-|u-t|), sq_abs (u-t)]
  have hint : Integrable (weight t) μ := by
    have : Measurable (weight t) := by unfold weight; fun_prop
    apply (hi.const_mul 2).mono' this.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => (norm_of_nonneg (nonneg t u)).trans_le (bound u)
  refine ⟨hint, (integral_mono hint (hi.const_mul 2) bound).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [zero_add] using hb) (by norm_num)

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

/-- Uniform local count for finitely many modes. -/
public theorem IsSpectrum.local_bound (hs : IsSpectrum S h)
    (R : Set (UDual G)) (hR : R.Finite) :
    ∃ C : ℝ, ∀ s : Finset ℝ, (∀ u ∈ s, ∃ ρ ∈ R, u ∈ (modeMeasure S h ρ).support) →
      ∀ t : ℝ, ∑ u ∈ s, (1+(u-t)^2)⁻¹ ≤ C * log (2 + |t|) := by
  choose c hc using fun ρ => basic _ (hs.pair ρ).growth
  refine ⟨∑ ρ ∈ hR.toFinset, ρ.dim * c ρ, fun s hsup t => ?_⟩
  calc
    _ ≤ ∑ u ∈ s, ∑ ρ ∈ hR.toFinset, ρ.dim * ((modeMeasure S h ρ).real {u} * weight t u) := by
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨ρ,hρ,hμ⟩ := hsup u hu
      refine le_trans ?_ (Finset.single_le_sum (fun σ _ => mul_nonneg (by positivity)
        (mul_nonneg measureReal_nonneg (nonneg t u))) (hR.mem_toFinset.mpr hρ))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (nonneg t u) ((by linarith [two_le_pi] : 1 ≤ 2*π).trans
        (hs.mass ρ u hμ))
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun ρ _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      obtain ⟨hi,hb⟩ := hc ρ t
      have hi' := setIntegral_finset s hi.integrableOn
      exact hi'.symm.trans_le ((setIntegral_le_integral hi
        (Filter.Eventually.of_forall (nonneg t))).trans hb)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
