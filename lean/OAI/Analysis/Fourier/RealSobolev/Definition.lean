module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Fourier metric on real Sobolev spaces

An element is a real spatial L² class. Its distance to another element
is the L² distance of their weighted complex Fourier transforms.
Mathlib's frequency variable is in cycles per unit length.
-/

namespace OAI.Analysis.Fourier.RealSobolev

@[expose] public noncomputable section
open MeasureTheory
open scoped FourierTransform Real

variable (d m : ℕ)

/-- Include a real vector into complex Euclidean space coordinatewise. -/
def complexify : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (RCLike.ofRealCLM (K := ℂ)).comp
      ((EuclideanSpace.proj i).restrictScalars ℝ))

/-- Physical L² classes on d-space with m real components. -/
abbrev Field := Lp (EuclideanSpace ℝ (Fin m)) 2
  (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The weight on the transform is (1 + |2πξ|²)^(k/2). -/
def weighted (k : ℕ) (f : Field d m) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin m) :=
  Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) ^ k •
    𝓕 ((complexify m).compLpL 2 volume f) ξ

/-- The inhomogeneous real Sobolev space. -/
def Space (k : ℕ) := {f : Field d m // MemLp (weighted d m k f) 2 volume}

/-- The weighted transform as an L² class. -/
def coefficients {k : ℕ} (f : Space d m k) :
    Lp (EuclideanSpace ℂ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  f.2.toLp (weighted d m k f.1)

instance {k : ℕ} : PseudoMetricSpace (Space d m k) :=
  PseudoMetricSpace.induced (coefficients d m) inferInstance

end

end OAI.Analysis.Fourier.RealSobolev
