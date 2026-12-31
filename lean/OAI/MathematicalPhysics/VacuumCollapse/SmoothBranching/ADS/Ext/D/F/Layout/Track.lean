module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance

/-!
# Opening the layout

Commissioning API. Given external carriers and any requested
standard lower charge ratio, build a foundry that accepts glider
choices. The glider choices have to work in the detune-only
arrangement returned by the first stage (the foundry); we do not
claim that gliders chosen without accounting for detuning would
be usable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

variable [Request] [Design] [Forecast] [ZoomCalc.Zoom]

class Track : Prop where
  build {c : Chance} {s : Choir} (hc : c.Valid) (hs : s.External c) (H : ℝ) :
    ∃ f : Foundry, f.c = c ∧ f.outside = s ∧ f.Good H ∧ f.Commissions

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
