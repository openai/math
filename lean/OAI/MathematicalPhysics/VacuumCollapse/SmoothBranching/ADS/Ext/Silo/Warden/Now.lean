module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mounted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store

/-!
# Current nomination; ingress

This budget is available before reconstruction of the whole incoming
soft metric. Indeed, the nomination is used in setting up parts of that
reconstruction. The masks here are also checkpoint data; see separately
the use in identifying geometry with that on a comparison scene.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [Cast] [Archive]

/-- Upper patch mask on ingress (main lane). -/
def upperK [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K4 → K :=
  shadowZ K4 K (Archive.upper point Hand.old)

/-- Lower patch mask on ingress (main lane). -/
def lowerK [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K4 → K :=
  shadowZ K4 K (Archive.lower point Hand.old)

/-- Basic mask budget including raw representative. -/
structure Masked [Zoom] (a : Slip) (f : K4 → K) (F : Hy ((Fin 4 → ℝ) → ℝ)) : Prop where
  models : Models f F
  time {t} (ht : IntK (a.time.inherited * t / (2 * K.pi))) (x) :
    f (AxK.shiftT t x) = f x
  width : UniformZ (a.x * c 92) f

/-- Current nomination: budgets available from checkpoint or first nomination. -/
class Now [NomNow] : Prop where
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Paid ((y).x * c 92) hall (y).time venue (5 - (y).X⁻¹) NomNow.g
  near [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Near hall (y).oldX NomNow.g
  const [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) : NomNow.g v = NomNow.g 0
  zero [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (v) :
    NomNow.g v = repairK hall.ann venue
  mount [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    Mounted (NomNow.g 0) (Archive.nominal point Hand.old) point.almanac.time.inherited
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0)
      (hl : lane = .main) : Masked y upperK (Archive.upper point Hand.old)
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0)
      (hl : lane = .main) : Masked y lowerK (Archive.lower point Hand.old)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
