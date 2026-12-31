module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PairReservation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge

/-!
# The polar solve at dawn

The effective-density solve (after the matinee) across the P
apertures. `Crest` gives a stationary background, not necessarily
axisymmetric, and the P marker, in readiness for the sweep.
We obtain accuracy on a "hall" in both caps. The metric can change
only sufficiently deep in the slab; and on the arms (halves
separated by a very thin waist) we preserve gauge accuracy as well.
Cf. ADS `rell`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Station Crew Radial Marshal Pairs

variable [Request] [Design] [Forecast] [Block]
  [Bell] [Aperture] [Vista] [T.Glide.Early] [Relay.Keel]
  [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]
  [Pen.Press] [Pen.Chief]
  [Backdrop] [DawnStock] [Ell.KRespond] [Registry]

namespace Polaris

abbrev payday : ℝ := 200 * openingYear.farPay
abbrev poleOffice (i : Ink) := (morningPacket.docket .pole).office i
def checkGauge (g : Cloth K) := DeT.w g (KerrK.bl dawnGroundK.a)

structure Crest (i : Ink) (g : Cloth K) : Prop where
  can : i ∈ Pairs.can
  standing : (poleOffice i).Standing (static g)
  regular : Regular (2 * opening.first) pier.lines.probes g
  time (x t) : g (AxK.shiftT t x) = g x
  dm_bound : Price 0 (EE.Spot.dm g)
  close : Price CapStage.entry (g - dawnVenueK)
  gap : Price Pairs.fee (g - dawnMist)
  support : Function.support (g - dawnMist) ⊆ pier.behind 0.35
  broad (x) : Hol (g - dawnMist) (pier.box T.sVal x)
  equation (v) : ∀ x ∈ pier.hall 16, Price payday ((poleOffice i).eff (static g) (v, x))
  arms : ∀ x ∈ pier.hall 16, pier.δ ≤ |pier.R x - pier.j| →
    Price payday (checkGauge g x - checkGauge dawnMist x)

end Polaris

class Polar : Prop where
  crest : ∃ i g, Polaris.Crest i g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
