module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Geometric recipes of a compact stage: common inputs

There are several uses of a recipe: posing a step with wave plans
for its own year; advancing plans a year ahead, to calculate oncoming
packets; doing preliminary work such as a stationary simulation; real
rendering of zoomed plans at a checkpoint.

A ticket carries the parameters for a year; in particular, it has access
to the underlying real-world data (`print`). This lets us specify even
discontinuous choices. For the actual geometric plans we need more than
the ticket: particularly, the **nominal metric**, as distinguished both
from the fixed reference and from the evolving metric. We put this sort
of additional data in a `ledger`. In the next-year use this architecture
lets us keep the same geometry when we really get to that year.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

/-- Switches for selecting and cropping the wave layers. -/
structure Survey where
  /-- In D's layers, crop to a portion of H. -/
  mild : Bool
  /-- Switch for relay layers in R. -/
  crop : Relay.Crop

def Survey.full : Survey := ⟨false, .full⟩

def Survey.lite : Survey := ⟨true, .lite⟩

variable [Request] [Design] [Forecast] [Zoom]

/-- Parameters for a year's geometry in a zoom. -/
structure Ticket where
  print : Hy Relay.Print
  hall : Hall K
  slip : Slip

/-- Everything we need to prescribe the geometry in a zoom,
including metric and aperture data at each slow angle. -/
structure Brochure extends Ticket where
  ledger : K → Relay.Ledger K

abbrev Brochure.nom (b : Brochure) (v : K) : Cloth K := (b.ledger v).nom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
