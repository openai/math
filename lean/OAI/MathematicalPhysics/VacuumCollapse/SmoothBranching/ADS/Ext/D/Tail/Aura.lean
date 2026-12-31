module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease

/-!
# Wages in the overlap after combining renewal proposals

We have special effective accuracy in the angular wake,
and wages towards low depth even into the aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp]
local notation "z" => Calendar.slip 1

open scoped Matrix

set_option quotPrecheck false in
local notation "lo" => (0.16e-6 * (z).dial.W)
set_option quotPrecheck false in
local notation "hi" => (3 * (z).dial.Hdiam)
set_option quotPrecheck false in
local notation "w" => (z).dialPrices.W

class Aura [NomNow] [NomNext] [TrayCoat] [MixBed] [MixPlate]
    [J.Anchor.Oracle] [J.Trainer.Lease] : Prop where
  near [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Bowl.MixWaiver true
  reserve [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    hall.Scan (y).X 0.02 x →
    lo ≤ hall.level x → hall.level x ≤ hi → ¬ (z).dial.Admit hall.ann 390 x →
    (Bowl.mixPrize v).Fits hall (hall.coneWidth (y).X 0.02)
      (12 * (z).year.P 31) (MixPlate.p v) x
  axial [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    lo ≤ hall.level x → hall.level x ≤ hi →
    ∀ t, MixBed.g v (AxK.rot t x) = AxK.rotM t * MixBed.g v x * (AxK.rotM t)ᵀ
  charge [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    lo ≤ hall.level x → hall.level x ≤ hi →
    Price ((y).f * (y).page.v 233.48) (MixBed.g v x - J.Trainer.Lease.now x)
  wx [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v q) :
    q ∈ hall.ann.pocketBand → lo ≤ q 2 → q 2 ≤ hi →
    Hol (fun p => MixBed.g p.1 (hall.ann.pocketChart p.2))
      (disc ((y).x * c 99.95) v ×ˢ box ![0.715*w, 0.715*w, 1.14*w, 0.727*w] q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
