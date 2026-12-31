module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Cash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Curtain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPrint

/-!
# Path geometry APIs

The relay geometry for overlaps and waste banks, at events
in the compact iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Silo Stage Room.Station Jetty

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [Rider] [Press] [Loom]

namespace Jetty

open D.Geo

variable [Zoom] [Widget]

abbrev sounding (b : Brochure) : Sounding :=
  (Widget.flagsK b.print.hall b.print.year).sound

abbrev Foamy (b : Brochure) : Prop :=
  Foam b.hall.ann b.slip.dial (sounding b)

/-- Short-chord inputs for dawn routing. -/
structure Shore (b : Brochure) : Prop where
  foam : Foamy b
  rich : RichFoam b.hall.ann b.slip.dial (sounding b)
  tide : ∀ i ∈ D.Geo.cells .main, ∀ e, Tide b.hall.ann b.slip.dial (sounding b)
    (row i) false ((Widget.staveK b.print.hall b.print.year false i).wing e)

end Jetty

/-- Paths between pens for activation, at a relay step. -/
class BadgeTheory : Prop where
  badge [D.Geo.Widget] [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {i : ℤ} {b : Brochure} {w : ℝ} :
    p.OK → Event p i b w → Foamy b → ∀ j, 3 ≤ j.val → Badge b j

variable [Facia] [Grain] [Peaks] [Backdrop] [T.Ridge] [T.Glide.Loop] [T.Glide.Early]

/-- Banks for the stationary iterations.

At dawn, stages through the layers, with taper and port requirements;
at renewal, a band. -/
class MeridianBasin : Prop where
  dawn [D.Geo.Widget] [T.Disk.Engine] [T.Bridge.Dawn] {b : Brochure} {w : ℝ} {upper} :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    Province.dawn.OK → Event Province.dawn 0 b w → Wallet.Still b → Shore b →
      Height b upper → Purvey b upper
  renew [AlmanacTables] [Script] [T.Bridge.Curtain]
    [Zoom] [Desk] [Desk.Compact] [Scenario] {b : Brochure} {w : ℝ} :
    letI := Scenario.calendar
    Province.actual.OK → Event Province.actual 0 b w → Wallet.Still b →
      BandBond (b.treat 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
