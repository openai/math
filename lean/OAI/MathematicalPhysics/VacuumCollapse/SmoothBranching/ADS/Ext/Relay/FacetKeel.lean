module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Pier

/-!
# Polar anatomy of the relay

At dawn we'll relate our general relay geometry (protection of score
regions under ruling motions) to detailed geometry at a junction.
The focus there is a waist and special slot for polar steering, with
coincidence sheets where denominators may vanish.

Data vocabulary; the laws come later. See ADS `rgeo`, `rell`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Room.Polaris

/-- Heading cosine and sine from polar incidence geometry. -/
class Pole.Survey [Request] [Design] [Forecast] where
  dot [Zoom] : Brochure → Bool → KV 4 → K
  z [Zoom] : Brochure → Bool → KV 4 → K

/-- Junction geometry. -/
class Keel [Request] [Design] [Forecast] where
  pier [Zoom] : Brochure → Pier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
