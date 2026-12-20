module
public import OAI.NumberTheory.BSD.C02.Tent.Plane

/-! Rotation invariance of Λ. -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits.Momentum MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_orthogonal_Λ (R : E ≃ₗᵢ[ℝ] E) : (Λ E).map R = Λ E := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let g (x : E × ℝ) := scaleInv x.2 • x.1
  have hg : Measurable g := by unfold g scaleInv; fun_prop
  have hr := R.continuous.measurable
  have ht : ((stdGaussian E).prod μ).map (Prod.map R id) =
      (stdGaussian E).prod μ := by
    rw [← Measure.map_prod_map _ _ hr measurable_id, stdGaussian_map, Measure.map_id]
  have hm : (((stdGaussian E).prod μ).map g).map R =
      ((stdGaussian E).prod μ).map g := by
    rw [Measure.map_map hr hg,
      show R ∘ g = g ∘ Prod.map R id by funext x; exact map_smul R _ _,
      ← Measure.map_map hg (hr.prodMap measurable_id), ht]
  have h := congrArg (·.restrict {0}ᶜ) hm
  rw [Measure.restrict_map hr (measurableSet_singleton _).compl,
    show R ⁻¹' {0}ᶜ = {0}ᶜ by ext; simp] at h
  exact h

lemma Plane.lambda_map_orthogonal (R : Plane ≃ₗᵢ[ℝ] Plane) :
    (Λ Plane).map R = Λ Plane :=
  map_orthogonal_Λ R

end OAI.NumberTheory.BSD.C02
