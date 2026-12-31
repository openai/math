module

public import OAI.MeasureTheory.Integral.IntegralLpNorm

public import OAI.Analysis.Fourier.WeightedSobolev.Definition
public import OAI.Analysis.Volterra.Equation

/-! # Sobolev mild solution

Navier–Stokes in conservative form, allowing also a prescribed drift as
in Paper I, "Rapid displacements of a viscous fluid". With viscosity
`ν > 0` and real coefficient `c` of the quadratic term, and drift `h`,
the equation is

`∂t u = ν Δu - P(div (u ⊗ (c u + h)) + (Dh)ᵀ u)`.

The space `HartleySpace w` includes the ordinary Sobolev spaces
`w = .poly k` and a class of Gevrey spaces. The basic local theory
assumes `2 ≤ w.order` and drift continuous into `HartleySpace (w.up 1)`.

As with `Mild`, the evolution makes sense even without a solenoidal
input. We also allow complex-valued inputs or drifts here. See
`Local` for the operator specifications and well-posedness.
-/

open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus OAI.MeasureTheory.Integral

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section
open _root_.MeasureTheory

namespace SobolevSolution
open scoped FastNormed FastVector FastLp FastSob

section

variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}

def liftDrift (w : Weight) (h : ℝ → R3 → V 3 𝕜) (t : ℝ) : HartleySpace (w.up 1) (V 3 𝕜) :=
  HartleySpace.ofFn (w.up 1) (h t)

/-- Condition on the prescribed drift (on all of ℝ for convenience). -/
structure IsDrift (w : Weight) (h : ℝ → R3 → V 3 𝕜) : Prop where
  cont : Continuous (liftDrift w h)
  eq : ∀ t x, liftDrift w h t x = h t x

/-- Real drift, extended in scalars. -/
def extendDrift (𝕜 : Type) [RCLike 𝕜] (h : ℝ → R3 → R3) (t : ℝ) (x : R3) :=
  ofRealVec 𝕜 (h t x)

local notation "X" => HartleySpace w (V 3 𝕜)
local notation "Y" => HartleySpace w (Mat 3 3 𝕜)

/-- Transpose derivative term for one-form transport. -/
def stretch : HartleySpace (w.up 1) (V 3 𝕜) →L[ℝ] X →L[ℝ] X :=
  HartleySpace.realizing fun B => ∀ h u x, B h u x = transp (jacobian h x) (u x)

/-- Free evolution. -/
def free (ν : ℝ) (f : X) (t : ℝ) : X :=
  HartleySpace.heat (ν * t) f

/-- Tensor and stretching contributions before applying the kernel. -/
def flux (c : ℝ) (h : ℝ → R3 → V 3 𝕜) (t : ℝ) (u : X) : Y × X :=
  let d := liftDrift w h t
  (HartleySpace.outer u (c • u + HartleySpace.toWeight w d), stretch d u)

/-- Minus the Leray heat operator applied to div of the tensor +
the vector (see `kernel_apply`). -/
def kernel (ν t s : ℝ) : (Y × X) →L[ℝ] X :=
  let τ := ν * (t - s);
  -((HartleySpace.stokes (𝕜 := 𝕜) (w := w) τ).coprod ((HartleySpace.heat τ).comp HartleySpace.leray))

variable (ν c : ℝ) (h : ℝ → R3 → V 3 𝕜) (f : HartleySpace w (V 3 𝕜))

/-- Sobolev mild solution on `[0,T]`. -/
abbrev SolvesWithDrift (T : ℝ) (u : ℝ → X) :=
  Volterra.Solves 0 T (kernel ν) (flux c h) (free ν f) u

/-- Maximal Sobolev lifespan. -/
def lifespanWithDrift : EReal :=
  Volterra.life 0 (kernel ν) (flux c h) (free ν f)

/-- Sobolev solution (for `0 ≤ t < lifespanWithDrift ν c h f`). -/
def solutionWithDrift : ℝ → X :=
  Volterra.sol 0 (kernel ν) (flux c h) (free ν f)

/-- Without prescribed drift. -/
abbrev Solves := SolvesWithDrift ν c 0 f
/-- Lifespan without prescribed drift. -/
abbrev lifespan := lifespanWithDrift ν c 0 f
/-- Solution without prescribed drift. -/
abbrev solution := solutionWithDrift ν c 0 f

end

/-! ## Reading the solution in Lebesgue spaces -/

open scoped ENNReal

section

scoped instance fact8 : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Weight}

/-- Intersection norm for L² and Lᵖ. -/
def maxLpNorm (p : ℝ≥0∞) (f : R3 → E) : ℝ :=
  max (integralLpNorm f 2 volume).toReal (integralLpNorm f p volume).toReal

omit [NormedSpace ℝ E] in
theorem maxLpNorm_eq {f : R3 → E} (p : ℝ≥0∞) (hf : AEStronglyMeasurable f volume) :
    maxLpNorm p f = max (eLpNorm f 2 volume).toReal (eLpNorm f p volume).toReal := by
  rw [maxLpNorm, integralLpNorm_eq hf, integralLpNorm_eq hf]

/-- `maxLpNorm 8`, on Sobolev inputs in the embedding regime. -/
def maxL2L8Norm (u : HartleySpace w E) : ℝ :=
  max ‖u.toL2‖ ‖u.toLp 8‖

end

end
end SobolevSolution

end

end

end OAI.MathematicalPhysics.NavierStokes
