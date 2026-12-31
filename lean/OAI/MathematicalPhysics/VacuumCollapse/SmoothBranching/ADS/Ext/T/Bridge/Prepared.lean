module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Flask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerHours

/-!
# How well to stock a first-year anchor

For the through-iteration metric at a private transition we won't need
to have solved for that metric before deciding how to stock it.
It suffices to know a tight forecast around the private sleeve --
through the first pitch. In particular the anchor applies to the metric
made using the full iteration in the main lane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Glide Stage Silo J.Anchor Fill

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Oracle] [Ridge] [Loop] [Fleet] [Vista] [Table]

class Prepared : Prop where
  startup [Cap] {l b r z} :
    Echoed (.base l) b r (annWidth l) →
    Related l b z →
    (∀ X, |tick l X| ≤ 1/4 →
      Price (firstF l * (firstMenu.v 231.94 : ℝ)) (b.gCart X - mood l X)) →
    let slip := Ext.Dawn.slip l
    Startup slip.year.junction (slip.junction (if l = .main then 1 else K.of T.mz))
      b z.pJ (lambda .base) (readCloth (Vista.venue l))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
