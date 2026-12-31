module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign

/-!
# Using the additional input for all bands
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

variable [Zoom] [Request] [Design] [Forecast] [Head.Flute]

/-- Assumptions if extending the wave play to all bands
and using the extra clock. -/
def Usage (i : Issue) (o : Option EChi) : Prop :=
  o.elim True fun e =>
    (∃ l, (i.alter e).Uses i.ann l) ∧
    e.lam.Nonempty ∧ (∀ c ∈ e.lam, Price (-(i.alter e).fee) c) ∧
    e.xi 0 = 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue
