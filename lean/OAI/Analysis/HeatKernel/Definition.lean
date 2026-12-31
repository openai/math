module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Heat and Stokes kernels

Physical kernels for the mild equation of Paper IV, §2 and others.
`V d` is the real spatial domain. Time parameters here are diffusion
times, and may be complex with positive real part.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section
open _root_.MeasureTheory Set
open scoped Real

namespace HeatKernel

open scoped FastNormed FastVector

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- Kernel of `exp(z Δ)`, for `re z > 0`. -/
def gaussianKernel (z : 𝕜) (x : V d) : 𝕜 :=
  (RCLike.sqrt (4 * π * z))⁻¹ ^ d * NormedSpace.exp (-((‖x‖ : 𝕜) ^ 2) / (4 * z))

open Classical in
/-- Heat action by convolution; defined also at zero as the identity.
The scalar `z` is diffusion time (so pass `ν * t` for viscosity `ν`). -/
def heat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (z : 𝕜) (f : V d → E) : V d → E :=
  if z = 0 then f else convolution (gaussianKernel z) f (ContinuousLinearMap.lsmul 𝕜 𝕜) volume

@[simp] theorem heat_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (f : V d → E) : heat (0 : 𝕜) f = f := by simp [heat]

/-- A coordinate of `oseen` as in Paper IV §2. -/
def oseenCoefficient (i j k : Fin 3) (z : 𝕜) (x : R3) : 𝕜 :=
  (if i = j then partialDeriv k (gaussianKernel z) x else 0) +
    ∫ s : ℝ in Ioi 0, iteratedPartialDeriv [i, j, k] (gaussianKernel (z + s)) x

/-- Kernel of `exp(z Δ) P div` for positive real-part `z`, Leray projector `P`. -/
def oseen (z : 𝕜) (x : R3) : (V 3 𝕜 →L[𝕜] V 3 𝕜) →L[𝕜] V 3 𝕜 :=
  ∑ i, ∑ j, ∑ k, oseenCoefficient i j k z x •
    ((EuclideanSpace.proj j).comp
      (ContinuousLinearMap.apply 𝕜 _ (unitVec k))).smulRight (unitVec i)

/-- Stokes-divergence operator by convolution for `re z > 0`. -/
def stokes (z : 𝕜) (F : R3 → (V 3 𝕜 →L[𝕜] V 3 𝕜)) : R3 → V 3 𝕜 :=
  fun x => ∫ y, oseen z y (F (x - y))

/-- A closed sector in the right half-plane, including the origin. -/
def heatSector (A : ℝ) : Set 𝕜 :=
  {z | 0 ≤ RCLike.re z ∧ ‖z‖ ≤ A * RCLike.re z}

end HeatKernel

end

end OAI.Analysis
