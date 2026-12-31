module

public import OAI.Analysis.Langlands.PositiveDistributions
public import OAI.Analysis.Langlands.SchwartzDensity
import Mathlib.Analysis.PSeries

/-!
# Positive tempered distributions are temperate measures
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter TopologicalSpace Metric
open scoped Distributions SchwartzMap ComplexOrder ContDiff

namespace OAI.Analysis.Langlands

open Langlands

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem hasTemperateGrowth_of_closedBall {μ : Measure E} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C)
    (h : ∀ n : ℕ, μ (closedBall 0 (n+1)) ≤ ENNReal.ofReal (C * (n+1 : ℝ)^N)) :
    μ.HasTemperateGrowth := by
  let S (n : ℕ) := {x : E | ‖x‖ ∈ Set.Icc (n : ℝ) (n+1)}
  have hS n : μ (S n) ≤ ENNReal.ofReal (C * (n+1 : ℝ)^N) :=
    (measure_mono (show S n ⊆ closedBall 0 (n+1) from
      fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2)).trans (h n)
  have hfin n := (hS n).trans_lt ENNReal.ofReal_lt_top
  have hU : ⋃ n, S n = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr
    ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
  refine ⟨⟨N+2, ?_⟩⟩
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : E)‖), Real.rpow_natCast]
  rw [← integrableOn_univ, ← hU]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro n
    refine IntegrableOn.of_bound (hfin n) (by fun_prop) 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  · have hs : Summable (fun n : ℕ ↦ 1 / (n+1 : ℝ)^2) := by
      simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    apply (hs.mul_left C).of_norm_bounded
    intro n
    refine (norm_setIntegral_le_of_norm_le_const (C := ((n+1 : ℝ)^(N+2))⁻¹)
      (hfin n) ?_).trans ?_
    · intro x hx
      rw [norm_norm, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (by gcongr; exact hx.1)) _)
    · have ht := ENNReal.toReal_le_of_le_ofReal (by positivity) (hS n)
      refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
      apply le_of_eq
      rw [pow_add]
      field_simp

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma schwartzBound_slow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 1 ≤ r) (f g : 𝓢(E, F)) (hg : ∀ x, g x = f (r⁻¹ • x)) (N : ℕ) :
    schwartzBound N g ≤ r^N * schwartzBound N f := by
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have h x : ‖L x‖ = r⁻¹ * ‖x‖ := by
    change ‖r⁻¹ • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← one_mul (r ^ N), ← one_pow N]
  apply schwartzBound_comp_clm L le_rfl hr _ _ f g (funext hg)
  · exact L.opNorm_le_bound zero_le_one fun x ↦ by
      rw [h]; gcongr; exact inv_le_one_of_one_le₀ hr
  · intro x
    rw [h, mul_inv_cancel_left₀ (by positivity : r ≠ 0)]

variable (T : 𝓢(E, ℂ) →L[ℂ] ℂ)

theorem hasTemperateGrowth_of_rep (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (h : ∀ f : 𝓓((⊤ : Opens E), ℂ), T f.toSchwartzMap = ∫ x, f x ∂μ) :
    μ.HasTemperateGrowth := by
  obtain ⟨N, C, hC, hT⟩ := clm_norm_le_schwartzBound (T.restrictScalars ℝ)
  let φ : 𝓢(E, ℂ) :=
    ((cutoffBump E).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (cutoffBump E).contDiff)
  apply hasTemperateGrowth_of_closedBall (N := N) (mul_nonneg hC.le (apply_nonneg (schwartzBound N) φ))
  intro n
  let f : 𝓓((⊤ : Opens E), ℂ) :=
    ⟨_, Complex.ofRealCLM.contDiff.comp (schwartzCutoff_contDiff n),
      (schwartzCutoff_hasCompactSupport n).comp_left Complex.ofReal_zero, Set.subset_univ _⟩
  have hsize := schwartzBound_slow (by simp : 1 ≤ (n:ℝ)+1) φ f.toSchwartzMap (fun _ ↦ rfl) N
  let B := closedBall (0:E) ((n:ℝ)+1)
  have hfin : μ B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  have hi : Integrable (schwartzCutoff n) μ :=
    (schwartzCutoff_contDiff n).continuous.integrable_of_hasCompactSupport
      (schwartzCutoff_hasCompactSupport n)
  calc μ.real B
    _ = ∫ _ in B, (1:ℝ) ∂μ := by simp
    _ = ∫ x in B, schwartzCutoff n x ∂μ :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx ↦
        (schwartzCutoff_eq_one n x (mem_closedBall_zero_iff.mp hx)).symm
    _ ≤ ∫ x, schwartzCutoff n x ∂μ := setIntegral_le_integral hi
      (Eventually.of_forall (schwartzCutoff_nonneg n))
    _ ≤ ‖T f.toSchwartzMap‖ := by
      rw [h]
      change _ ≤ ‖∫ x, (schwartzCutoff n x : ℂ) ∂μ‖
      rw [integral_complex_ofReal, Complex.norm_real]
      exact le_abs_self _
    _ ≤ C * ((n+1 : ℝ)^N * schwartzBound N φ) :=
      (hT _).trans (mul_le_mul_of_nonneg_left hsize hC.le)
    _ = _ := by ring

theorem measure_of_positive_tempered
    (hp : ∀ f : 𝓓((⊤ : Opens E), ℂ), (∀ x, 0 ≤ f x) → 0 ≤ T f.toSchwartzMap) :
    ∃ μ : Measure E, IsLocallyFiniteMeasure μ ∧ μ.HasTemperateGrowth ∧
      ∀ f, T f = ∫ x, f x ∂μ := by
  obtain ⟨μ, hμ, h⟩ := measure_of_positive_top
    (T.comp (TestFunction.toSchwartzMapCLM ℂ)).toLinearMap hp
  have hg := hasTemperateGrowth_of_rep T μ h
  exact ⟨μ, hμ, hg, congrFun (TestFunction.denseRange_toSchwartzMap.equalizer T.continuous
    (SchwartzMap.integralCLM ℂ μ).continuous (funext h))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- To test positivity, it suffices to test squares of real test functions. -/
theorem positive_of_sq {Ω : Opens E} (L : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ)
    (hp : ∀ (f : 𝓓(Ω, ℂ)) (g : 𝓓(Ω, ℝ)), (∀ x, f x = (g x : ℂ)^2) → 0 ≤ L f)
    (f : 𝓓(Ω, ℂ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
  obtain ⟨b, hb, -⟩ := exists_test_one f.hasCompactSupport f.tsupport_subset
  let b2 : 𝓓(Ω, ℝ) := ⟨_, b.contDiff.mul b.contDiff,
    b.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans b.tsupport_subset⟩
  let B := TestFunction.postcompCLM Complex.ofRealCLM b2
  have ht : Tendsto (fun ε : ℝ ↦ L f + ε * L B) (𝓝[>] 0) (𝓝 (L f)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun ε : ℝ ↦ L f + ε * L B) by fun_prop).tendsto 0
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  have he x : 0 < (f x).re + ε := add_pos_of_nonneg_of_pos (hf x).1 hε
  let g : 𝓓(Ω, ℝ) := ⟨fun x ↦ b x * √((f x).re + ε), b.contDiff.mul
    (((Complex.reCLM.contDiff.comp f.contDiff).add contDiff_const).sqrt fun x ↦ (he x).ne'),
    b.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans b.tsupport_subset⟩
  refine hp _ g fun x ↦ ?_
  have hB : B x = (b x : ℂ) * b x := by simp [B, b2]
  change f x + (ε : ℂ) * B x = _
  rw [hB, ← Complex.ofReal_pow]
  change _ = ((↑((b x * √((f x).re + ε)) ^ 2) : ℂ))
  rw [mul_pow, Real.sq_sqrt (he x).le, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, show ((f x).re : ℂ) = f x from Complex.ext rfl (hf x).2]
  by_cases hx : x ∈ tsupport f
  · rw [subset_of_mem_nhdsSet hb hx]; simp
  · rw [image_eq_zero_of_notMem_tsupport hx]; ring

end OAI.Analysis.Langlands
