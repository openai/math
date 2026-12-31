module

public import OAI.Analysis.VectorCalculus.Definition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Newtonian and Biot–Savart kernels

These definitions handle both whole-space and workspace velocity laws.
See e.g. Paper I § on transport and diffusion of vorticity, Paper III §RW.e,
and Paper IV §F.

Use `L = 0` in free space. For workspace models we cut off the Newtonian
kernel before taking its gradient; `L` is the torus sidelength for periodic
applications. Periodic fields are functions on Euclidean space here.
-/

open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

namespace BiotSavart

/-- Radial Gevrey-2 cutoff used in `newtonKernel`.
Equals 1 through 1/4; zero past 3/8. -/
def newtonCut (r : ℝ) : ℝ :=
  Real.smoothTransition (3 - 8 * r)

def newtonKernel (L : ℝ) (x : R3) : ℝ :=
  (4 * Real.pi * ‖x‖)⁻¹ * if 0 < L then newtonCut (‖x‖ / L) else 1

/-- The smooth error term; distributionally `Δ newtonKernel = -δ + newtonError`. -/
def newtonError (L : ℝ) (x : R3) : ℝ :=
  if x = 0 then 0 else coordLaplacian (newtonKernel L) x

/-- Potential of a field. For `L > 0` one can use nondecaying (e.g. periodic) fields. -/
def newtonianPotential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : R3 → E) (x : R3) : E :=
  ∫ y, newtonKernel L (x - y) • f y

/-- Induced velocity. This is `curl (newtonianPotential L f)` for continuous fields
(compactly supported, or `L > 0`).
When `L > 0` and all source-observer distances are at most `L / 4`, this
is still precisely the free-space velocity there. -/
def biotSavart {𝕜 : Type} [RCLike 𝕜] (L : ℝ) (f : R3 → V 3 𝕜) (x : R3) : V 3 𝕜 :=
  ∫ y, cross (WithLp.toLp 2 fun i => RCLike.ofReal (partialDeriv i (newtonKernel L) (x - y))) (f y)

end BiotSavart

end

end OAI.Analysis.PotentialTheory
