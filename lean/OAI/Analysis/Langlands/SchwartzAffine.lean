module

public import OAI.Analysis.Langlands.SchwartzMultiplier

/-!
# Schwartz seminorm bounds for affine pullbacks
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma norm_jet_comp_clm {f : E → F} (hf : ContDiff ℝ ∞ f)
    (L : D →L[ℝ] E) (n : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf _ (WithTop.coe_le_coe.mpr le_top)]
  simpa using (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

/-- Seminorm bound for pullback along a linear embedding. -/
lemma schwartzBound_comp_clm (L : D →L[ℝ] E) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hL : ‖L‖ ≤ A) (hL' : ∀ x, ‖x‖ ≤ B * ‖L x‖) (f : 𝓢(E, F)) (g : 𝓢(D, F))
    (hg : ⇑g = f ∘ L) (N : ℕ) :
    schwartzBound N g ≤ A ^ N * B ^ N * schwartzBound N f := by
  have hA' := zero_le_one.trans hA
  have hB' := zero_le_one.trans hB
  apply schwartzBound_le_of_bound (by positivity)
  intro k hk n hn x
  rw [hg]
  calc
    _ ≤ (B * ‖L x‖)^k * (‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖^n) := by
      gcongr
      · exact hL' x
      · exact norm_jet_comp_clm (f.smooth ⊤) L n x
    _ = ‖L‖^n * B^k * (‖L x‖^k * ‖iteratedFDeriv ℝ n f (L x)‖) := by ring
    _ ≤ _ :=
      mul_le_mul
        (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hL _).trans (pow_le_pow_right₀ hA hn))
          (pow_le_pow_right₀ hB hk) (by positivity) (by positivity))
        ((f.le_seminorm ℝ k n _).trans (seminorm_le_schwartzBound hk hn f))
        (by positivity) (by positivity)

/-- Seminorm bound for translations. -/
lemma schwartzBound_translate (f g : 𝓢(E, F)) (y : E) (hg : ∀ x, g x = f (x - y)) (N : ℕ) :
    schwartzBound N g ≤ (1 + ‖y‖) ^ N * (2 ^ N * schwartzBound N f) := by
  apply schwartzBound_le_of_bound (by positivity)
  intro k hk n hn x
  rw [funext hg, iteratedFDeriv_comp_sub]
  have hx : ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
    have := norm_add_le (x-y) y
    rw [sub_add_cancel] at this
    nlinarith [norm_nonneg y, norm_nonneg (x-y)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)) ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hk)
    (one_add_le_schwartzBound hk hn f _) (by positivity) (by positivity)

variable {ι : Type*} {l : Filter ι}

/-- Joint continuity of translations (stated for nets). -/
lemma tendsto_schwartz_translate [FiniteDimensional ℝ E]
    {f : ι → 𝓢(E, F)} {f₀ : 𝓢(E, F)} (hf : Tendsto f l (𝓝 f₀))
    {y : ι → E} {y₀ : E} (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ SchwartzMap.compSubConstCLM ℝ (y i) (f i)) l
      (𝓝 (SchwartzMap.compSubConstCLM ℝ y₀ f₀)) := by
  apply tendsto_schwartz'
  · intro N
    obtain ⟨C, hc⟩ := schwartzBound_eventually_le hf N
    refine ⟨(1 + (‖y₀‖ + 1))^N * (2^N * C), ?_⟩
    filter_upwards [hc, hy.norm.eventually (ge_mem_nhds (lt_add_one _))] with i hi hi'
    exact (schwartzBound_translate _ _ _ (fun _ ↦ rfl) _).trans (by gcongr)
  · exact fun x ↦ hf.eval (tendsto_const_nhds.sub hy)

variable [FiniteDimensional ℝ D]

/-- Uniform lower bound near an injective linear map. -/
lemma eventually_clm_lower {L₀ : D →L[ℝ] E} (h : Function.Injective L₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ (L : D →L[ℝ] E) in 𝓝 L₀, ∀ x, ‖x‖ ≤ B * ‖L x‖ := by
  obtain ⟨C, -, hC⟩ := L₀.toLinearMap.injective_iff_antilipschitz.mp h
  refine ⟨1 + 2 * C, by simp, ?_⟩
  have hc : Continuous (fun L : D →L[ℝ] E ↦ (C : ℝ) * ‖L₀ - L‖) := by fun_prop
  filter_upwards [(hc.tendsto L₀).eventually
    (ge_mem_nhds (show (C : ℝ) * ‖L₀ - L₀‖ < 1 / 2 by simp))] with L hL x
  have h₁ : ‖x‖ ≤ C * ‖L₀ x‖ := by simpa using hC.le_mul_dist x 0
  have h₂ : ‖L₀ x‖ ≤ ‖L₀ - L‖ * ‖x‖ + ‖L x‖ :=
    (norm_le_norm_sub_add _ _).trans (by gcongr; exact (L₀ - L).le_opNorm _)
  linarith [mul_le_mul_of_nonneg_right hL (norm_nonneg x),
    mul_le_mul_of_nonneg_left h₂ C.coe_nonneg, norm_nonneg (L x)]

/-- Joint continuity at injective linear maps. -/
lemma tendsto_schwartz_comp_clm
    {L : ι → (D →L[ℝ] E)} {L₀ : D →L[ℝ] E}
    (hL : Tendsto L l (𝓝 L₀)) (hinj : Function.Injective L₀)
    {f : ι → 𝓢(E, F)} {f₀ : 𝓢(E, F)} (hf : Tendsto f l (𝓝 f₀))
    {g : ι → 𝓢(D, F)} {g₀ : 𝓢(D, F)}
    (hg : ∀ᶠ i in l, ⇑(g i) = f i ∘ L i) (hg₀ : ⇑g₀ = f₀ ∘ L₀) :
    Tendsto g l (𝓝 g₀) := by
  apply tendsto_schwartz'
  · intro N
    obtain ⟨C, hc⟩ := schwartzBound_eventually_le hf N
    obtain ⟨B, hB, hb⟩ := eventually_clm_lower hinj
    refine ⟨(‖L₀‖ + 1)^N * B^N * C, ?_⟩
    filter_upwards [hg, hc, hL.eventually hb,
      hL.norm.eventually (ge_mem_nhds (lt_add_one _))] with i hi hi' hli hli'
    have := zero_le_one.trans hB
    exact (schwartzBound_comp_clm _ (by simp) hB hli' hli _ _ hi _).trans (by gcongr)
  · intro x
    rw [hg₀, Function.comp_apply]
    exact (hf.eval (((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _).comp hL)).congr'
      (hg.mono fun _ hi ↦ congrFun hi.symm x)

lemma tendsto_schwartz_comp_equiv
    {L : ι → (D ≃L[ℝ] E)} {L₀ : D ≃L[ℝ] E}
    (hL : Tendsto (fun i ↦ (L i : D →L[ℝ] E)) l (𝓝 (L₀ : D →L[ℝ] E)))
    {f : ι → 𝓢(E, F)} {f₀ : 𝓢(E, F)} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i ↦ SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (L i) (f i))
      l (𝓝 (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L₀ f₀)) :=
  tendsto_schwartz_comp_clm hL L₀.injective hf (Eventually.of_forall fun _ ↦ rfl) rfl

end OAI.Analysis.Langlands
