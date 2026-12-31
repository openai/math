module

public import OAI.Analysis.Langlands.SchwartzNorm
public import OAI.Analysis.Langlands.SchwartzComplete
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds and convergence for Schwartz multipliers
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Growth bound through derivative order `N`. -/
def JetGrowth (g : E → G) (N d : ℕ) (C : ℝ) : Prop :=
  ∀ n ≤ N, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C * (1 + ‖x‖) ^ d

lemma JetGrowth.nonneg {g : E → G} {N d : ℕ} {C : ℝ}
    (hg : JetGrowth g N d C) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (hg 0 (Nat.zero_le _) 0)

lemma jetGrowth_schwartz (g : 𝓢(E, G)) (N : ℕ) : JetGrowth g N 0 (schwartzBound N g) := by
  intro n hn x
  simp only [pow_zero, mul_one]
  refine le_trans ?_ (seminorm_le_schwartzBound (Nat.zero_le _) hn g)
  simpa using g.le_seminorm ℝ 0 n x

/-- Quantitative continuity of multiplication by a function of temperate growth.
The product `h` can, e.g., be constructed with `SchwartzMap.bilinLeftCLM`. -/
lemma schwartzBound_bilin (B : G →L[ℝ] F →L[ℝ] H) {g : E → G}
    (hg : ContDiff ℝ ∞ g) {N d : ℕ} {C : ℝ} (hb : JetGrowth g N d C)
    (f : 𝓢(E, F)) (h : 𝓢(E, H)) (he : ∀ x, h x = B (g x) (f x)) :
    schwartzBound N h ≤ ‖B‖ * (2 ^ N * (C * (2 ^ (N+d) * schwartzBound (N+d) f))) := by
  have hC := hb.nonneg
  let D := 2 ^ (N+d) * schwartzBound (N+d) f
  have hD : 0 ≤ D := by unfold D; positivity
  apply schwartzBound_le_of_bound (by positivity)
  intro k hk n hn x
  rw [funext he]
  have hn' : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine le_trans (mul_le_mul_of_nonneg_left
    (B.norm_iteratedFDeriv_le_of_bilinear hg (f.smooth ⊤) x hn') (by positivity)) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C * D) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn
      rw [mul_assoc (n.choose i : ℝ), mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (1 + ‖x‖)^k * ((C * (1 + ‖x‖)^d) * ‖iteratedFDeriv ℝ (n-i) f x‖) := by
          gcongr
          · exact le_add_of_nonneg_left (by norm_num)
          · exact hb i hi' x
        _ = C * ((1 + ‖x‖)^(k+d) * ‖iteratedFDeriv ℝ (n-i) f x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_add_le_schwartzBound (N := N + d) (by omega) (by omega) f x) hC
    _ ≤ 2 ^ N * (C * D) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

variable {ι : Type*} {l : Filter ι}

lemma schwartzBound_eventually_le {f : ι → 𝓢(E, F)} {f₀ : 𝓢(E, F)}
    (hf : Tendsto f l (𝓝 f₀)) (N : ℕ) :
    ∃ C, ∀ᶠ i in l, schwartzBound N (f i) ≤ C :=
  ⟨_, (((continuous_schwartzBound N).tendsto _).comp hf).eventually
    (ge_mem_nhds (lt_add_one _))⟩

lemma tendsto_schwartz' [FiniteDimensional ℝ E]
    {f : ι → 𝓢(E, F)} {f₀ : 𝓢(E, F)}
    (hb : ∀ N, ∃ C, ∀ᶠ i in l, schwartzBound N (f i) ≤ C)
    (h : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x))) :
    Tendsto f l (𝓝 f₀) := by
  refine tendsto_schwartz (fun k n ↦ ?_) h
  obtain ⟨C, hc⟩ := hb (max k n)
  exact ⟨C, hc.mono fun _ hi ↦
    (seminorm_le_schwartzBound (le_max_left ..) (le_max_right ..) _).trans hi⟩

/-- Products converge in Schwartz space when one factor does so, and the other
converges pointwise with uniform bounds of temperate growth. -/
lemma tendsto_schwartz_bilin [FiniteDimensional ℝ E]
    (B : G →L[ℝ] F →L[ℝ] H) {g : ι → E → G} {g₀ : E → G}
    (hg : ∀ x, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x)))
    (hs : ∀ᶠ i in l, ContDiff ℝ ∞ (g i))
    (hb : ∀ N, ∃ d C, ∀ᶠ i in l, JetGrowth (g i) N d C)
    {f : ι → 𝓢(E, F)} {f₀ : 𝓢(E, F)} (hf : Tendsto f l (𝓝 f₀))
    {h : ι → 𝓢(E, H)} {h₀ : 𝓢(E, H)}
    (he : ∀ᶠ i in l, ∀ x, h i x = B (g i x) (f i x))
    (he₀ : ∀ x, h₀ x = B (g₀ x) (f₀ x)) :
    Tendsto h l (𝓝 h₀) := by
  apply tendsto_schwartz'
  · intro N
    obtain ⟨d, C, hc⟩ := hb N
    obtain ⟨D, hd⟩ := schwartzBound_eventually_le hf (N+d)
    refine ⟨‖B‖ * (2^N * (C * (2^(N+d) * D))), ?_⟩
    filter_upwards [hc, hd, hs, he] with i hi hi' hsm hei
    have := hi.nonneg
    exact (schwartzBound_bilin B hsm hi _ _ hei).trans (by gcongr)
  · intro x
    rw [he₀]
    exact ((B.continuous₂.tendsto _).comp ((hg x).prodMk_nhds (hf.eval_const x))).congr'
      (he.mono fun _ hi ↦ (hi x).symm)

/-- Joint continuity of pointwise bilinear operations in Schwartz space. -/
lemma continuous_schwartz_bilin [FiniteDimensional ℝ E] [TopologicalSpace ι]
    (B : G →L[ℝ] F →L[ℝ] H) {g : ι → 𝓢(E, G)} {f : ι → 𝓢(E, F)}
    (hg : Continuous g) (hf : Continuous f)
    {h : ι → 𝓢(E, H)} (he : ∀ i x, h i x = B (g i x) (f i x)) :
    Continuous h := by
  refine continuous_iff_continuousAt.mpr fun i ↦ ?_
  refine tendsto_schwartz_bilin (g := fun j ↦ ⇑(g j)) B
    (fun x ↦ (hg.tendsto i).eval_const x)
    (Eventually.of_forall fun j ↦ (g j).smooth ⊤) ?_ (hf.tendsto i)
    (Eventually.of_forall he) (he i)
  intro N
  obtain ⟨C, hc⟩ := schwartzBound_eventually_le (hg.tendsto i) N
  refine ⟨0, C, hc.mono fun j hj n hn x ↦ (jetGrowth_schwartz (g j) N n hn x).trans ?_⟩
  gcongr

end OAI.Analysis.Langlands
