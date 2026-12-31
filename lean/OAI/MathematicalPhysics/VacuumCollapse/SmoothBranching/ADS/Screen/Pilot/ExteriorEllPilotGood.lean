module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Vacuum stationary pilots
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot

set_option autoImplicit false

@[expose] public section

open ZoomCalc Ext

variable [Zoom]

structure Good (P : Pilot) : Prop extends Shape P where
  ricci : ∀ x ∈ extAF P.width, EE.Spot.ricci P.g x = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot
