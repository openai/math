module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon.Enable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlRestForecast

/-!
# Passage from WKB to exact stations

See `Enable`. Here we specialize to the particular outputs of the
geometric optics construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon

set_option autoImplicit false

@[expose] public section

noncomputable section

class API : Prop where
  enabled : Enabled Forecast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon
