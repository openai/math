module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Start-up: buyer requirements

Already before improving depth, we accept a metric, plate, and coat for
the year. They have to give good accuracy on the current scan away from
low depth; here we use the *plain* effective fields with the year's packets.
They also provide the upper boundary conditions for the depth improvement,
including special regularity in the annular pocket.

These are minimal requirements; only the metric and plate will be changed
to reach lower depth, not the coat.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules]
variable [T.Glide.Early] [RSky.Lamp] [NomNow]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

open scoped Matrix

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

set_option quotPrecheck false in
local notation "bar" => (1e7 * (y).dial.a)
set_option quotPrecheck false in
local notation "scan" => hall.Scan (y).X (-0.02)

/-- Test for effective accuracy before start-up improvement. -/
def Passes (g : K → Cloth K) (p : K → Plate K) (f : K → Coat K KC)
    (v : K) (x : Fin 4 → K) (e : ℝ) : Prop :=
  (PlainPrize hall.lam current.toTicket (current.ledger v) (f v) (g v)).Fits
    hall (hall.coneWidth (y).X (-0.02)) e (p v) x

structure Buyer (g : K → Cloth K) (p : K → Plate K) (f : K → Coat K KC) : Prop where
  gross : Warden.Gross ((y).x * c 89) hall (y).time venue (5 - (y).X⁻¹) g
  price (v x) : Price ((y).f * (y).page.v 234.2) (g v x - venue x)
  plate : Plate.Clad ((y).x * c 90) hall y p
  debut : Plate.Debut Plate.Rules.vortex ⟨point.toSite, point.hall, point.almanac⟩ hall y (p 0).H
  no_phase (v) : (p v).S = 0
  coat : PreClasp current id f
  drive : PreDrive current f
  blank (v i) : i ∈ cells hall.lane .full → (i.rank = 0 ∨ i.rank = 4) → f v i = 0
  upper (v j x) : bar ≤ hall.level x → scan x →
    current.through ((j.val : ℤ) - 1) v x ≤ 0.977 →
    Passes g p f v x (54.8 * (y).year.p j)
  inlet (v x) : bar ≤ hall.level x → hall.level x ≤ 3 * bar → scan x →
    Passes g p f v x (55.1 * (y).year.p 0)
  gold (v x) : bar ≤ hall.level x → hall.level x ≤ 3 * bar → scan x →
    ¬ (y).dial.Admit hall.ann 240 x → Passes g p f v x (8.3 * (y).year.P 31)
  axial (v t x) : bar ≤ hall.level x → hall.level x ≤ 3 * (y).dial.Ldiam →
    g v (AxK.rot t x) = AxK.rotM t * g v x * (AxK.rotM t)ᵀ
  wx (v q d) : q ∈ hall.ann.pocketBand → bar ≤ q 2 → q 2 ≤ 3 * (y).dial.Ldiam →
    ExactPrice d (q 2) →
    Hol (fun p => g p.1 (hall.ann.pocketChart p.2))
      (disc ((y).x * c 80) v ×ˢ box ![0.5*d + 0.73*(y).x, 0.5*d + 0.73*(y).x,
        d + 0.74*(y).x, 0.5*d + 0.78*(y).x] q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
