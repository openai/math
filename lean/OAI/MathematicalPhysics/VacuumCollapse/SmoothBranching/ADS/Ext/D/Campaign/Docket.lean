module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Radios
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket

/-!
# Docket for an era

Collecting credentials: earlier oracle and axial office.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc E E.Engine Silo Stage
variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]
abbrev manifest := nowTicket.filmIssue
abbrev sequel := nextTicket.slip
abbrev annual := Place.Book.openSet manifest.y manifest.h
end

variable [Size] [Cast]

class Network where
  locale [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Office annual

variable [Radios] [Network]

/-- The era office, using the main earlier oracle. -/
def embassy [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Office annual :=
  { Network.locale with rig.oracle := Radios.main }

class Docket [Charter] : Prop where
  honest [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Office.Honest manifest sequel embassy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
