module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Orbit.Density


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open RS CAT

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- Density of primitive charge on an equivariant orbit. -/
theorem Primitive.orbit (e : Primitive X) (φ : A → X) (hφ : LipAt φ 1)
    (he : ∀ g : A, IsUnit g → ∃ p : X → X, Isometry p ∧
      (∀ f : ℂ → X, e.mass (p ∘ f) = e.mass f) ∧
      ∀ h : A, IsUnit h → p (φ h) = φ (g * h)) :
    ∃ s : Seminorm ℝ (ℂ →L[ℝ] A), ∀ f : ℂ → A, ∀ z,
      ContDiffAt ℝ 1 f z → f z = 1 →
      HasDensityAt (e.mass (φ ∘ f)) z (s (fderiv ℝ f z) ^ 2) := by
  exact Orbit.result e φ hφ he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
