module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

/-!
# Epoch drums

Epoch family indexed by level a in [.1,100] (larger level,
larger region). `play` uses a chart which can be stationary, or
e.g. a chart constructed by continuation of the nonlinear solution;
see `Rims` for specifications including comparisons between charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section

noncomputable section

open Wedge

variable [Epoch] [Cur]

/-- Aligned drum at level a, using aligned-to-Eulerian φ. -/
def play (φ : X 4 → X 4) (a : ℝ) : Drum where
  o := Cyl.focus
  b := rates
  r := fun x ↦ radial (φ x) - a * rimDelta
  upper := 0.01 * a * rimWidth
  lower := -0.05 * rimWidth
  patch := rimPatch
  tail := rimTail

/-- Fixed drum using the stationary chart. -/
def drum (a : ℝ) : Drum :=
  play station.orbit.phi a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
