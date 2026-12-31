module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The continuous inclusion of test functions into Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open TopologicalSpace
open scoped Distributions SchwartzMap ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Compacts E} {Ω : Opens E}

namespace OAI.Analysis.Langlands.ContDiffMapSupportedIn
open _root_.ContDiffMapSupportedIn
open Langlands

/-- A smooth function supported in a compact set is a Schwartz function. -/
def toSchwartzMap (f : 𝓓_{K}(E, F)) : 𝓢(E, F) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

@[simp] lemma coe_toSchwartzMap (f : 𝓓_{K}(E, F)) : ⇑f.toSchwartzMap = ⇑f := rfl

@[fun_prop]
lemma continuous_toSchwartzMap :
    Continuous (toSchwartzMap : 𝓓_{K}(E, F) → 𝓢(E, F)) := by
  let L : 𝓓_{K}(E, F) →ₗ[ℝ] 𝓢(E, F) :=
    ⟨⟨toSchwartzMap, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine (ContDiffMapSupportedIn.withSeminorms ℝ ..).continuous_of_isBounded
    (schwartz_withSeminorms ℝ ..) L ?_
  obtain ⟨C, hC⟩ := K.isCompact.isBounded.exists_norm_le
  rintro ⟨k, n⟩
  refine ⟨{n}, ⟨|C| ^ k, by positivity⟩, ?_⟩
  rw [Finset.sup_singleton]
  intro f
  change SchwartzMap.seminorm ℝ k n f.toSchwartzMap ≤ |C| ^ k * N[ℝ]_{K, n} f
  have h0 : 0 ≤ |C| ^ k * N[ℝ]_{K, n} f := by positivity
  apply SchwartzMap.seminorm_le_bound _ _ _ _ h0
  intro x
  rw [coe_toSchwartzMap]
  by_cases hx : x ∈ (K : Set E)
  · exact mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) ((hC x hx).trans (le_abs_self C)) _)
      (norm_iteratedFDeriv_apply_le_seminorm_top ℝ) (norm_nonneg _) (by positivity)
  · simpa [f.iteratedFDeriv_zero_on_compl hx] using h0

open Topology Filter

lemma isEmbedding_toSchwartzMap :
    IsEmbedding (toSchwartzMap : 𝓓_{K}(E, F) → 𝓢(E, F)) := by
  refine ⟨isInducing_iff_nhds.mpr fun f ↦ le_antisymm
    (tendsto_iff_comap.mp (continuous_toSchwartzMap.tendsto f)) ?_, ?_⟩
  · rw [← tendsto_id', (ContDiffMapSupportedIn.withSeminorms ℝ ..).tendsto_nhds]
    intro n ε hε
    filter_upwards [((schwartz_withSeminorms ℝ ..).tendsto_nhds toSchwartzMap
      f.toSchwartzMap).mp tendsto_comap (0, n) ε hε] with g hg
    apply lt_of_le_of_lt _ hg
    rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (apply_nonneg ..)]
    intro x _
    simpa only [pow_zero, one_mul] using! (g - f).toSchwartzMap.le_seminorm ℝ 0 n x
  · intro f g h
    ext x
    exact DFunLike.congr_fun h x

end OAI.Analysis.Langlands.ContDiffMapSupportedIn

namespace OAI.Analysis.Langlands.TestFunction
open _root_.TestFunction
open Langlands

/-- Regard a test function as a Schwartz function. -/
def toSchwartzMap (f : 𝓓(Ω, F)) : 𝓢(E, F) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

@[simp] lemma coe_toSchwartzMap (f : 𝓓(Ω, F)) : ⇑f.toSchwartzMap = ⇑f := rfl

/-- Continuous linear inclusion of test functions into Schwartz space. -/
def toSchwartzMapCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] :
    𝓓(Ω, F) →L[𝕜] 𝓢(E, F) :=
  TestFunction.mkCLM 𝕜 toSchwartzMap (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ ContDiffMapSupportedIn.continuous_toSchwartzMap)

@[simp] lemma toSchwartzMapCLM_apply (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    (f : 𝓓(Ω, F)) : toSchwartzMapCLM 𝕜 f = f.toSchwartzMap := rfl

@[fun_prop]
lemma continuous_toSchwartzMap :
    Continuous (toSchwartzMap : 𝓓(Ω, F) → 𝓢(E, F)) :=
  (toSchwartzMapCLM ℝ).continuous

end OAI.Analysis.Langlands.TestFunction
