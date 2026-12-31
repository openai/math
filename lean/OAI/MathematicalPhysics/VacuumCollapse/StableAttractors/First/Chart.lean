module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords

/-!
# The punctured-space chart

On the union of the two cylinders map into punctured four-space using
the global time q of V B1.1 for the first coordinate. We use the physical
metric components in this chart; they are dimensionless because all four
coordinates scale as length. See First.ChartAPI, First.ChartCone,
First.ChartRay.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Cyl

def step (r : ℝ) := Real.smoothTransition ((r - 0.6) / 0.3)

/-- Map from the cylinder of side `s` to punctured space, blending in 0.6 ≤ r ≤ 0.9.
Keeps radial directions; spatial output zero at the center (division by zero is zero). -/
def pun (s : Side) (x : X 4) : X 4 :=
  let r := r s x
  let τ := match s with
    | .inner => x 0
    | .outer => r - x 0
  let a := (1 - step r) * Real.exp (-τ)
  let b := step r * Real.exp (r - τ)
  X.cons (b - a) (((a * r + b * (1.5 - r)) / rad x) • X.tail x)

/-- Larger chart domains (overlap margins). -/
def chart := {x : X 4 | rad x < 1.5}

def unpun (s : Side) := Function.invFunOn (pun s) chart

/-- Rescaled components of a covariant 2-tensor in the cylinder coordinates. -/
def toPair (g : GField) : Pair :=
  fun s x => Real.exp (-2 * ell s x) • pullMetric (pun s) g x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
