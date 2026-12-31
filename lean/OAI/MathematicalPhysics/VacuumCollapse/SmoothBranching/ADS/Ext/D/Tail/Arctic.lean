module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage

/-!
# Reconstructing the sleeve

Cheap preliminary wages for reconstruction of the special low-depth
piece of the metric. These include a coupling to a real decoding rule
for the sleeve.

* On ingress (after the first step) a K sleeve is available with the
  required width, corresponding to the real decoded data. It feeds
  into reconstruction of the full incoming metric.
* On egress there is a similar sleeve corresponding to the data to
  be used next; and it's exactly the outgoing metric in the range of
  interest.

These interfaces do not include all the special width properties at
low depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra
open scoped Matrix

/-- Coupling and basic wages. -/
structure ArcticRead [Request] [Design] [Forecast] [Zoom] (s : Slip)
    (g : Cloth K) (G : Hy (Cloth ℝ)) : Prop where
  models : Models g G
  symm (x) : (g x).IsSymm
  time {t} (ht : IntK (s.time.inherited * t / (2 * K.pi))) (x) :
    g (AxK.shiftT t x) = g x
  axial (t x) :
    g (AxK.rot t x) = AxK.rotM t * g x * (AxK.rotM t)ᵀ
  width : UniformZ (s.x * c 91) g

open Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- Ingress. -/
class Arctic [Awning] [ArcticSleeve] : Prop where
  read [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    ArcticRead y ArcticSleeve.g (Awning.read point Hand.old)

/-- Egress. -/
class Roundtrip [Written] [OutBed] [Awning] : Prop where
  exists_read [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ g, ArcticRead z g (Awning.read point.next Written.new) ∧
      ∀ x, 5e-8 * Hall.collar (z).X ≤ hall.level x →
        hall.level x ≤ 600 * ((z).X ^ 10)⁻¹ → g x = OutBed.g x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
