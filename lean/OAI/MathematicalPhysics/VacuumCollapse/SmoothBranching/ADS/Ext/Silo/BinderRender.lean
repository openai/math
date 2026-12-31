module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderLobby

/-!
# Geometry at the compact checkpoints

Compatibility of the staves for an entire year, as well as
footprint scores, on both sides. The underlying packets can be
discrete choices from printer data; it's important that we have
the same data to begin with. On top of that there are the matching
continuous quantities like the nomination metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage
open Desk Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]

/-- Rendering for a full survey at a checkpoint. -/
structure Copy [Zoom] (b : Brochure) (v : K) (p : Hy Relay.Print) (l : Hy (Relay.Ledger ℝ)) :
    Prop where
  ledger : (b.ledger v).Link l
  lobby : (b.lobby .full v).Link (cells b.hall.lane .full) (lobbyRaw p l .full)
  through (j : ℤ) : ModelsOn (b.through j v) (throughRaw p l j) Set.univ

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [RSky.Lamp] [Warden.Archive] [Cast]

/-- Incoming geometry, year already running. -/
class RenderTheory [NomNow] : Prop where
  copy [Zoom] [Desk] [Compact] [Scenario] [Hand] :
    letI := calendar
    (Calendar.slip 0).age ≠ 0 → ∀ v, Copy current v (imprint point) (paper point Hand.old)

/-- Outgoing geometry for the year ahead. -/
class ExitTheory [NomNext] [Written] : Prop where
  copy [Zoom] [Desk] [Compact] [Scenario] [Hand] :
    Copy ahead 0 (imprint point.next) (paper point.next Written.new)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
