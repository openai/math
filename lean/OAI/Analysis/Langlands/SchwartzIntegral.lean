module

public import OAI.Analysis.Langlands.VectorIntegral
public import OAI.Analysis.Langlands.SchwartzNorm
public import OAI.Analysis.Langlands.SchwartzComplete

/-!
# Integrating in Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f : X → 𝓢(E, F)} {g : 𝓢(E, F)}

lemma lcIntegrable_schwartz (hm : AEStronglyMeasurable f μ)
    (hi : ∀ n, Integrable (fun x ↦ schwartzBound n (f x)) μ) : LCIntegrable f μ :=
  lcIntegrable_of_withSeminorms schwartzBound_withSeminorms hm hi

lemma lcIntegrable_schwartz' (hm : AEStronglyMeasurable f μ)
    (hi : ∀ n, ∃ w : X → ℝ, Integrable w μ ∧ ∀ᵐ x ∂μ, schwartzBound n (f x) ≤ w x) :
    LCIntegrable f μ := by
  refine lcIntegrable_schwartz hm fun n ↦ ?_
  obtain ⟨w, hw, h⟩ := hi n
  refine hw.mono' ((continuous_schwartzBound n).comp_aestronglyMeasurable hm) ?_
  simpa only [Real.norm_of_nonneg (apply_nonneg _ _)] using h

/-- Point evaluation. -/
def schwartzEval (y : E) : 𝓢(E, F) →L[ℝ] F where
  toFun g := g y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const _

@[simp] lemma schwartzEval_apply (y : E) (h : 𝓢(E, F)) : schwartzEval y h = h y := rfl

lemma LCIntegrable.eval (hf : LCIntegrable f μ) (y : E) :
    Integrable (fun x ↦ f x y) μ := hf.clm (schwartzEval y)


instance schwartz_polynormableSpace : PolynormableSpace ℝ 𝓢(E, F) :=
  schwartzBound_withSeminorms.toPolynormableSpace

instance schwartz_metrizableSpace : TopologicalSpace.MetrizableSpace 𝓢(E, F) := by
  have : (uniformity 𝓢(E, F)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  exact UniformSpace.metrizableSpace

variable [CompleteSpace F]

lemma HasLCIntegral.eval (hf : HasLCIntegral f g μ) (y : E) :
    g y = ∫ x, f x y ∂μ := hf.clm (schwartzEval y)

lemma LCIntegrable.of_eval (hf : LCIntegrable f μ) (h : ∀ y, g y = ∫ x, f x y ∂μ) :
    HasLCIntegral f g μ := by
  obtain ⟨g', hg⟩ := hf.exists_integral
  have : g = g' := SchwartzMap.ext fun y ↦ (h y).trans (hg.eval y).symm
  exact this.symm ▸ hg

end OAI.Analysis.Langlands
