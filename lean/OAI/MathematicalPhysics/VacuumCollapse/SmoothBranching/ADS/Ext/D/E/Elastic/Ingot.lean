module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestVoltage

/-!
# Test probes for compact axial steering

A low aperture interface for the placement step. Feed in local
germ data and the frequency of one payment unit (both as in
`Touch`); get two tempest tests per configuration type. See F.D5,
ADS annuli.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra

open Place Place.Voltage

class Ingot [Request] [Design] where
  storm [Zoom] : (Touch.GermVar → K) → K → Storm 2
  valid [Zoom] (g cash) : (storm g cash).Valid
  readable [Zoom] {α β : Type} [Reps α β] (g : α → Touch.GermVar → K) (cash : α → K) :
    (∀ i, Lifts (fun a => g a i)) → Lifts cash →
      Storm.Readable (fun a => storm (g a) (cash a))

variable [Request] [Design] [Forecast] [Zoom] [Ingot]

def Ingot.checks (b : Book) (c : Touch.Chart) : Storm 2 :=
  Ingot.storm (c.germ b.ann b.lam) (c.frequency b.ann b.mz)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic
