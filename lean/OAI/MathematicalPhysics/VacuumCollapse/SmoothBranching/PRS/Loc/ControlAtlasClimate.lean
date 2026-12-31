module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoom

/-! # Optical setting -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc

set_option autoImplicit false

@[expose] public section

/-- Geometric and size requirements on a site. -/
structure Climate (l : Loc) : Prop extends l.Fair where
  rig : Way.Rig l.site.way l.site.K l.site.H
  tiny : Way.Tiny l.site.way l.site.T

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc
