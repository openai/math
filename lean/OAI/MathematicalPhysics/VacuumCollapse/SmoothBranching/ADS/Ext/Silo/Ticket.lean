module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency

/-!
# The extra packet on a ticket

For the transition waves too we use a recipe with access to real printer data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

abbrev filmIssue [Request] [Design] [Forecast] [Zoom] (t : Ticket) : D.G.Issue :=
  ⟨t.slip, t.hall, t.print.hall, t.print.year⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket
