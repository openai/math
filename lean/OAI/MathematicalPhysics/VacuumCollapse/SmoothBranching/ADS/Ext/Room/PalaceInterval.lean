module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire

/-!
# Exposure payments

Charges paid from far-side renewal to the next nomination.
See ADS "Renewal of compact equations".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Stage.Scenario Silo

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "z" => Calendar.slip 1

variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Harbor.Morn] [Harbor.Shed]

/-- Agreement with both starting fields on selector support.
This can be promised before the full update: in particular it does
not use the two-year sweep. -/
class Interval [TrayBed] [Shade] : Prop where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (main : lane = .main) (v x) (mask : 1/5 < Shade.upper x) :
    Price ((z).x * (z).page.v 226) (sun v x - TrayBed.g v x)
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (main : lane = .main) (v x) (mask : 1/5 < Shade.lower x) :
    Price ((z).x * (z).page.v 226) (twinMist x - TrayBed.g v x)

local notation "y" => Calendar.slip 0

/-- Exposure credit for later use in matching the limit.
In the satellite overlap we also retain a sharp statement
for the optical phase. -/
class Farewell [TrayBed] [TrayPlate] : Prop where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (main : lane = .main) (later : (y).age ≠ 0)
      (x) (lo : 3.1995 ≤ Hall.radius x) (hi : Hall.radius x ≤ 3.2605) :
    Price (y).x (TrayBed.g 0 x - Harbor.scenario.shed x)
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (main : lane = .main) (later : (y).age ≠ 0)
      (x) (h : (2.7395 ≤ Hall.radius x ∧ hall.R x ≤ 0.00045) ∨ -0.11 ≤ hall.off x) :
    Price (y).x (TrayBed.g 0 x - baseMist x)
  vacant [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (main : lane = .main) (later : (y).age ≠ 0)
      (u : Plate.Pt K) (hu : u.2 ≠ 0) (h : -0.11 ≤ hall.off u.1) :
    (TrayPlate.p 0).S u = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
