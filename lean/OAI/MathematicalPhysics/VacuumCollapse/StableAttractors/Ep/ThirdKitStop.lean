module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork

/-!
# Stopping times of station flights
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl Ray
variable [Epoch] [Cur]

/-- Exit time through a closed work level, defined as infimum of the bad times.
See `Kit.Cast.Exit` in `Atlas` for the crossing property on our launches. -/
def rayStop (u : ℝ) (z : Phase 3) (a : ℝ) : ℝ :=
  sInf {t | u ≤ t ∧ event t (flow stationI 0 u t z) ∉ work a}

/-- Exterior stop: a fixed gap past the outer horizon crossing. -/
def ruleStop (u : ℝ) (z : Phase 3) : ℝ :=
  sInf {t | birth station.wide u z ≤ t ∧
    Passage.gapOut station.wide station.H u z t ≤ -(design.δ / 2)}

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
