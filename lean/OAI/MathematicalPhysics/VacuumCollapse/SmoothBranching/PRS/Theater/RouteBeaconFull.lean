module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.ControlForwardGapShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.OutwardManifestExtra

/-!
# Full setup for WKB-to-exact passage
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater

set_option autoImplicit false

@[expose] public section

noncomputable section

structure Full (w : Theater) : Prop where
  online : w.Online
  extra : w.desk.Extra
  shadow : w.Shadow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater
