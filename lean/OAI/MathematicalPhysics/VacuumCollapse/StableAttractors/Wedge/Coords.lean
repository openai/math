module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source coordinates

Shared conventions for [V] F1.4, H1, H5 and ESlow. Aligned chart is centered
at spatial `o`; angular coordinates are `X.tail (X.tail x - o)` for event x.
We use the barrier correction exponent .1 α₁ (first angular index, `0` in Lean)
instead of .1 α in terms of the nearby common weight α.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl

/-- The two angular weights (defeq `Rates.α` from `Sixth.Mark` when available). -/
def αs (b : Rates) : X 2 := fun i ↦ b.b i / b.κ

/-- The three spatial weights. Coordinate 0 is v. -/
def wt (b : Rates) : X 3 := X.cons 1 (αs b)

/-- Spatial dilation, based at 0. -/
def dil (b : Rates) (d : ℝ) (x : X 3) : X 3 :=
  fun i ↦ d ^ wt b i * x i

/-- Angular part of the dilation. -/
def adil (b : Rates) (d : ℝ) (θ : X 2) : X 2 :=
  fun i ↦ d ^ αs b i * θ i

/-- Depth on a comoving shell. -/
def depth (b : Rates) (τc τ : ℝ) : ℝ := Real.exp (b.κ * (τ - τc))

/-- Comoving → aligned, on the shell with depth 1 at τc. -/
def com (o : X 3) (b : Rates) (τc : ℝ) (x : X 4) : X 4 :=
  X.cons (x 0) (o + dil b (depth b τc (x 0)) (X.tail x))

/-- Aligned → comoving. -/
def uncom (o : X 3) (b : Rates) (τc : ℝ) (x : X 4) : X 4 :=
  X.cons (x 0) (dil b (depth b τc (x 0))⁻¹ (X.tail x - o))

/-- Anisotropic radius of θ. For admissible weights (`Weights b`): zero if
θ=0, else the unique positive d sending θ to the Euclidean unit sphere
on applying the inverse dilation. -/
def rho (b : Rates) (θ : X 2) : ℝ :=
  Classical.epsilon fun d ↦ (θ = 0 ∧ d = 0) ∨ (0 < d ∧ len (adil b d⁻¹ θ) = 1)

def barrierExp (b : Rates) : ℝ := αs b 0 / 10

/-- Barrier graph at width C. -/
def barrier (b : Rates) (C : ℝ) (θ : X 2) : ℝ :=
  rho b θ * (C - rho b θ ^ barrierExp b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
