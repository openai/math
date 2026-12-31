module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir

/-!
# The stamp criterion to use for the vortex

The rule is to be chosen *before* choosing how the ledger will be
maintained. It is part of setting up the ledger.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Criterion to use on stored vortex patch prescriptions. -/
class Rule [Request] [Design] [Forecast] [Block] where
  rule : Plate.Rule

open Stage Stage.Scenario

/-- Recall works at the budgets of either year (in fact for
arbitrary choice of the exponent). -/
class Sound [Request] [Design] [Forecast] [Block] [Aperture] [Silo.Vista]
    [Rule] [Script] [Cast] : Prop where
  sound [Zoom] [Desk] [Desk.Compact] [Scenario] [Stage.Hand] (x : ℝ) (hx : 0 < x) :
    Plate.Sound Rule.rule point.toSite (x * c 84) (x * c 80)
      hall (hall.aperture/2) (hall.d ^ s 350)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
