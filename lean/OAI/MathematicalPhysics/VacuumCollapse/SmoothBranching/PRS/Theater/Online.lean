module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasTheater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.ControlAtlasClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.Cert

/-! # Operating setting for WKB -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater

set_option autoImplicit false

@[expose] public section

open Ultra

/-- Eligibility for WKB up through the forecast. -/
structure Online (w : Theater) : Prop where
  climate : w.Climate
  clear : Ev (w.site.way.Centered w.box.δ)
  cert : w.desk.Cert w.box

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater
