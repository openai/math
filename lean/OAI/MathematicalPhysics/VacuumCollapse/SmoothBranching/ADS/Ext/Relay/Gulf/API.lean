module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier

/-!
# Footprints and layout at the mouth

See `Pier`. Here we specify when these facts are available. In particular,
for erosion protection we use a call involving two consecutive years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo D.Geo DSL

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [Press]

/-- Layout of the lit portions. -/
class Pierhead : Prop where
  layout [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → ∀ i : ℤ, i = 0 ∨ i = 1 → Layout s.b (Calendar.slip i).dial

variable [Loom]

/-- Footprint laws. -/
class Channel : Prop where
  plan [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Plan s.b
  pier [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → e.pair → Pier e.y.b e.z.b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf
