module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Server
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed

/-!
# Lighting the bridge lamp

The regularity of grazing data in each main step. It is
set with the clock of the global exterior solution. The phase
argument allows time shifts in year zero; for the later steps
one can just use phase zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Harbor Stage Desk

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Lamp]

/-- The lamp in a given setting, with arbitrary nominal year. -/
structure Lighting [Zoom] (p : Port) (y : Slip) : Prop where
  indep (z : Slip) : Lamp.k p.world y = Lamp.k p.world z
  link (r : Hy (Almanac ℝ)) {v} {w : Hy ℝ} : Reads v w →
    (Lamp.k p.world y v).Link (Lamp.raw p.world r w)
  fair :
    Relay.Grazing.Fair p.dw p.d p.m p.slow (Lamp.k p.world y)
  fixed :
    Relay.Grazing.Fair p.dw p.d p.m p.slow (fun _ => Lamp.k p.world y 0)
  period (δ v w t s R φ) : p.Time δ → p.slow * δ = (w-v) + p.slow * (s-t) →
    let g := Lamp.k p.world y
    (g w).x s R φ = (g v).x t R φ ∧
    (g w).ζ s R φ = (g v).ζ t R φ ∧
    (g w).a s φ = (g v).a t φ

class Lit [Script] : Prop where
  main [Zoom] [Desk] [Compact] [Scenario] :
    Scenario.lane = .main → ∀ y : Slip, Lighting scenario y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
