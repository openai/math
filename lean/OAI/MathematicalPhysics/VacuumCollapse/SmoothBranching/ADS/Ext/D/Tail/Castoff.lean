module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease

/-!
# Special ingress wages towards low depth

These are important to enable upcoming renewal and radial solution.
In the annular pocket we have sharp, depth-dependent widths and
axial symmetry. And we have special accuracy, both relative to the
active stationary continuation and (outside an aperture) for the
effective equation.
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

open scoped Matrix

set_option quotPrecheck false in
local notation "W" => Hall.collar (y).X

class Castoff [NomNow] [TrayBed] [TrayPlate] [TrayCoat]
    [J.Anchor.Oracle] [J.Trainer.Lease] : Prop where
  axial [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    0.12e-6 * W ≤ hall.level x → hall.level x ≤ 400 * (y).dial.a →
    ∀ t, TrayBed.g v (AxK.rot t x) = AxK.rotM t * TrayBed.g v x * (AxK.rotM t)ᵀ
  wx [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v q) :
    q ∈ hall.ann.pocketBand → 0.12e-6 * W ≤ q 2 → q 2 ≤ 400 * (y).dial.a →
    ∀ d, ExactPrice d (q 2) →
      Hol (fun p => TrayBed.g p.1 (hall.ann.pocketChart p.2))
        (disc ((y).x * c 93) v ×ˢ box ![0.695*d, 0.695*d, 1.11*d, 0.705*d] q)
  charged [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    0.155e-6 * W ≤ hall.level x → hall.level x ≤ 200 * (y).dial.a →
    Price ((y).f * (y).page.v 233.5) (TrayBed.g v x - J.Trainer.Lease.now x)
  fresh [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    0.155e-6 * W ≤ hall.level x → hall.level x ≤ 200 * (y).dial.a →
    ¬ (y).dial.Admit hall.ann 200 x →
    (∀ i j, Price (5 * (y).year.P 31) ((Bowl.inPrize v).E x i j)) ∧
    (∀ ξ, ξ ⬝ᵥ ξ = 1 → Price (5 * (y).year.P 31)
      ((TrayPlate.p v).target (x, ξ) - (Bowl.inPrize v).graph (x, ξ)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
