module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastHush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Quiet

/-!
# Clearance for initialization

Basic conditions on the persistent data to allow movements
along the narrowed annulus during initialization. Also,
there is polar room away from it.

See `hush`. Here `Lamp` aggregates some conditions satisfied
by these data before constructing pencils (`LampTheory`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo Room.Zones

variable [Request] [Design] [Forecast] [Block]

structure Lamp [Zoom] (a : Hall K) (y : Slip) : Prop where
  polar {x : KV 4} : 2 ≤ |x 3| → x ∈ (hush a y).away ∧ ¬(hush a y).near x
  stable {x} : x ∈ (hush a y).away → disc (s 650) x ⊆ (hush a y).away
  ok {p : ℝ} : s 700 ≤ p → (hush a y).OK a.h p
  plumb {p α : ℝ} : s 700 ≤ p → 1000 * (s 620 : ℝ) ≤ α → 1000 * α ≤ p →
    (hush a y).Plumb a.ann p (s 610) α

class LampTheory [Aperture] [Vista] [Bell] [Rider] : Prop where
  lamp [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → (Calendar.slip 0).age = 0 → Lamp p.hall (Calendar.slip 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
