module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face

/-!
# Annular width specification

For use during initialization (year zero). ADS rell, especially
the refinement at the annulus; `level` is the signed annular
level, `width` a tiny wavelength-related aperture scale.
See `Zones.Hush.quiet` for the motion using these parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Room

variable [Request] [Design] [Forecast] [Block] [Zoom]

def hush (a : Hall K) (y : Slip) : Zones.Hush where
  away := {x | (0 ≤ a.level x ∨ High (s 640) (a.level x)) ∧ Zones.capped (a.off x) 0.15}
  level := a.level
  edge := s 620
  width := y.dial.a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
