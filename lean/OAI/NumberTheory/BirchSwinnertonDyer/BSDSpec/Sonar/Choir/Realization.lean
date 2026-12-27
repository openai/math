module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Radical
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.CLT
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Core

/-!
# Gaussian realization of Hom
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

theorem gaussian : Gaussian := by
  exact {
    kernels := kernelLaws
    ordinary := Trace.Moment.corner_one
    radical _ _ := radical
    realized P _ _ X := realization_of_positive P X (features X).positive
    }

open scoped InnerProductSpace in
/-- The pairing factors through a finite-dimensional Euclidean space. -/
theorem euclidean {I : Type} [Fintype I] (X : I → Voice) :
    ∃ (K : Type) (_ : Fintype K) (f : (I → ℂ) →ₗ[ℂ] EuclideanSpace ℂ K),
      ∀ a b, pairing X a b = ⟪f b, f a⟫_ℂ := by
  exact features X

open Abelian in
theorem radical_tones {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ)
    (ha : (pairing X a a).re = 0)
    (v : FinitePrime ℚ) (j : ℕ) : ∑ i, a i * tones (X i).D v j = 0 := by
  exact radical_tones_aux X a ha v j

theorem radical_mix {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ)
    (ha : (pairing X a a).re = 0) : mix X a = 0 := by
  exact radical X a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
