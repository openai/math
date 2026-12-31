module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Basic

/-!
# Redshifted round fronts

The first-shell horizon-washing stage uses a slab written in nonsingular
coordinates for the comparison geometry (Schwarzschild). Denote the adapted
advanced time by t and the adapted radius (inverse AP w) by x. Write

  U = 3 − x,     a = 2m,      r = a − t U .

Here r is the ordinary radius. Radial outgoing photons solve x' = −U²/r.
We calibrate the fronts by the first integral U exp(−t U/a).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Red

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def masses := Icc (0.999 : ℝ) 1
def params := Icc (-0.001 : ℝ) 0.001

variable (m : ℝ)

def first (t u : ℝ) : ℝ :=
  u * Real.exp (-t*u / (2*m))

/-- Initial U of comparison front for parameter β. -/
def initial (β : ℝ) : ℝ :=
  first m 1 (2*m - 2) + β

def U (β t : ℝ) : ℝ :=
  Classical.epsilon fun u =>
    u ∈ Ioo (-0.01) 0.01 ∧ first m t u = initial m β

/-- Final radius (in ordinary coordinates). -/
def radius (β : ℝ) : ℝ :=
  2*m - U m β 1

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Red
