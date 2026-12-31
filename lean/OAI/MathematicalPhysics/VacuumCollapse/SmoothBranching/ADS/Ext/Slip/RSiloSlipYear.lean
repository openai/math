module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac

/-!
# Year of a slip

Feed the calendar data of a generation into the year pricing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
variable [Request] [Design] [Forecast] [Zoom]

abbrev year (s : Slip) : Year :=
  ⟨s.page, s.x, s.pos⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip
