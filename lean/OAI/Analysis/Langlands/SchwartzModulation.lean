module

public import OAI.Analysis.Langlands.SchwartzIntegral
public import OAI.Analysis.Langlands.PairSchwartz
public import OAI.Analysis.Langlands.SchwartzMultiplier
public import OAI.Analysis.Langlands.SchwartzExp

/-!
# Modulation action on Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

open Topology Filter
open scoped SchwartzMap ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]


/-- Phase function of a character (cycles). -/
def charExponent (L : E →L[ℝ] ℝ) : E →L[ℝ] ℂ :=
  ((2*π:ℝ) • I) • ofRealCLM.comp L

lemma charExponent_apply (L : E →L[ℝ] ℝ) (x : E) :
    charExponent L x = ((2*π*L x:ℝ) : ℂ) * I := by simp [charExponent]; ring

@[simp] lemma charExponent_re (L : E →L[ℝ] ℝ) (x : E) :
    (charExponent L x).re = 0 := by rw [charExponent_apply, mul_I_re]; simp

/-- Modulation action (cycles). -/
def modulate (L : E →L[ℝ] ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  SchwartzMap.smulLeftCLM F (exp ∘ charExponent L)

lemma modulate_apply_exp (L : E →L[ℝ] ℝ) (f : 𝓢(E, F)) (x : E) :
    modulate L f x = exp (charExponent L x) • f x := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_cexp (charExponent L).hasTemperateGrowth
      (fun y ↦ (charExponent_re L y).le)) f x

lemma modulate_apply (L : E →L[ℝ] ℝ) (f : 𝓢(E, F)) (x : E) :
    modulate L f x = (Real.fourierChar (L x) : ℂ) • f x := by
  rw [modulate_apply_exp, charExponent_apply, Real.fourierChar_apply]

lemma schwartzBound_modulate (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : E →L[ℝ] ℝ) (f : 𝓢(E, F)),
      schwartzBound N (modulate L f) ≤ C * (1+‖L‖)^N * schwartzBound N f := by
  let B : ℂ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ
  refine ⟨‖B‖ * (2*π)^N * 2^N * 2^N, by positivity, fun L f ↦ ?_⟩
  have hL : ‖charExponent L‖ ≤ (2*π)*(1+‖L‖) := by
    apply (charExponent L).opNorm_le_bound (by positivity)
    intro x
    rw [charExponent_apply, norm_mul, norm_I, mul_one, norm_real, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π), mul_assoc (2*π)]
    exact mul_le_mul_of_nonneg_left ((L.le_opNorm x).trans (by gcongr; simp)) (by positivity)
  have hj : JetGrowth (exp ∘ charExponent L) N 0 (((2*π)*(1+‖L‖))^N) := by
    intro n hn x
    refine (norm_iteratedFDeriv_cexp_linear_le (charExponent L) n x).trans ?_
    rw [charExponent_re, Real.exp_zero, one_mul, pow_zero, mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) hL n).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (by simp)) hn)
  refine (schwartzBound_bilin B (hasTemperateGrowth_cexp (charExponent L).hasTemperateGrowth
    (fun y ↦ (charExponent_re L y).le)).1
    hj f _ (modulate_apply_exp L f)).trans (le_of_eq ?_)
  rw [Nat.add_zero, mul_pow]
  ring

variable [FiniteDimensional ℝ E]

@[fun_prop] lemma continuous_modulate {X : Type*} [TopologicalSpace X]
    {L : X → E →L[ℝ] ℝ} (hL : Continuous L) {f : X → 𝓢(E, F)} (hf : Continuous f) :
    Continuous (fun x ↦ modulate (L x) (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_schwartz
  · intro k n
    obtain ⟨C, -, h⟩ := schwartzBound_modulate (E := E) (F := F) (max k n)
    have hc : Continuous (fun x ↦ C * (1+‖L x‖)^(max k n) * schwartzBound (max k n) (f x)) :=
      Continuous.mul (by fun_prop) ((continuous_schwartzBound _).comp hf)
    obtain ⟨c, hc⟩ := (hc.tendsto x).isBoundedUnder_le
    refine ⟨c, ?_⟩
    rw [eventually_map] at hc
    filter_upwards [hc] with y hy
    exact (seminorm_le_schwartzBound (le_max_left k n) (le_max_right k n) _).trans
      ((h (L y) (f y)).trans hy)
  · intro y
    simp_rw [modulate_apply_exp, charExponent_apply]
    apply Continuous.tendsto
    exact Continuous.smul (by fun_prop) (hf.eval_const y)

omit [FiniteDimensional ℝ E] in
lemma schwartzBound_complex_smul_le (N : ℕ) (z : ℂ) (f : 𝓢(E, F)) :
    schwartzBound N (z • f) ≤ ‖z‖ * schwartzBound N f := by
  apply schwartzBound_le (by positivity)
  intro k hk n hn
  let p : Seminorm ℂ 𝓢(E, F) := SchwartzMap.seminorm ℂ k n
  have he g : SchwartzMap.seminorm ℝ k n g = p g := le_antisymm
    (SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg ..) (g.le_seminorm ℂ k n))
    (SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg ..) (g.le_seminorm ℝ k n))
  rw [he]
  change p (z • f) ≤ _
  rw [map_smul_eq_mul, ← he]
  exact mul_le_mul_of_nonneg_left (seminorm_le_schwartzBound hk hn f) (norm_nonneg _)

/-- Dual evaluation pairing. -/
def dualPairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun := ContinuousLinearMap.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : (dualPairing E).IsPerfPair :=
  .of_bijective _ ⟨fun _ _ h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x,
    fun L ↦ ⟨L.toContinuousLinearMap, rfl⟩⟩

lemma integrable_one_add_schwartz [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.HasTemperateGrowth] (N : ℕ) (f : 𝓢(E, F)) :
    Integrable (fun x ↦ (1+‖x‖)^N * ‖f x‖) μ := by
  simp_rw [add_pow, Finset.sum_mul]
  apply integrable_finsetSum
  intro n _
  simp_rw [one_pow, one_mul, mul_right_comm _ (N.choose n : ℝ)]
  exact (f.integrable_pow_mul μ _).mul_const _

section
variable [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]

lemma lcIntegrable_modulate (μ : Measure (E →L[ℝ] ℝ)) [μ.HasTemperateGrowth]
    (f : 𝓢(E, F)) (g : 𝓢((E →L[ℝ] ℝ), ℂ)) :
    LCIntegrable (fun L ↦ g L • modulate L f) μ := by
  apply lcIntegrable_schwartz'
  · exact (g.continuous.smul (continuous_modulate continuous_id
      (continuous_const (y := f)))).aestronglyMeasurable
  intro N
  obtain ⟨C, -, h⟩ := schwartzBound_modulate (E := E) (F := F) N
  refine ⟨_, (integrable_one_add_schwartz μ N g).const_mul (C * schwartzBound N f),
    Eventually.of_forall fun L ↦ ?_⟩
  refine (schwartzBound_complex_smul_le ..).trans ((mul_le_mul_of_nonneg_left
    (h L f) (norm_nonneg _)).trans (le_of_eq ?_))
  ring

lemma integral_modulate [CompleteSpace F]
    (μ : Measure (E →L[ℝ] ℝ)) [μ.IsAddHaarMeasure]
    (f : 𝓢(E, F)) (g : 𝓢((E →L[ℝ] ℝ), ℂ))
    (h : 𝓢(E, F)) (hh : ∀ x, h x = pairFT (dualPairing E) μ g x • f x) :
    HasLCIntegral (fun L ↦ g L • modulate L f) h μ := by
  apply (lcIntegrable_modulate μ f g).of_eval
  intro x
  rw [hh, pairFT, ← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun L ↦ ?_)
  change (((Real.fourierChar (L x) : ℂ) * g L) • f x) = g L • modulate L f x
  rw [mul_comm, mul_smul, modulate_apply]

end

lemma vanishes_mul_of_modulate [CompleteSpace F] (T : 𝓢(E, F) →L[ℂ] ℂ)
    (f : 𝓢(E, F)) (hf : ∀ L, T (modulate L f) = 0)
    (g : 𝓢(E, ℂ)) (h : 𝓢(E, F)) (hh : ∀ x, h x = g x • f x) :
    T h = 0 := by
  borelize (E →L[ℝ] ℝ)
  let μ : Measure (E →L[ℝ] ℝ) := Measure.addHaar
  obtain ⟨g, rfl⟩ := (pairFTCLM_isHomeomorph (dualPairing E) μ).surjective g
  have e := (integral_modulate μ f g h hh).clm (T.restrictScalars ℝ)
  simpa [hf] using e

end OAI.Analysis.Langlands
