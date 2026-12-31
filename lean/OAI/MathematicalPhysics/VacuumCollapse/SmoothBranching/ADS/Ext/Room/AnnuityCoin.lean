module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory

/-!
# Era incomes

The stages of WKB roles (cf. ADS `rell`, `rattach`) need a shared supply of
estimates on the era configurations, packaged as `Cash`. These cover:

* the initial, morning configuration;
* the single and paired configurations for the current step;
* the tomorrow configuration to prepare the turnover.

Providers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Stage.Scenario Relay Silo Station

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

class FirstCoin : Prop where
  cash {k : Case} :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    k.morning → morningPacket.Cash k 0 Province.dawn fun _ _ => True

variable [Script] [Cast] [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond]
attribute [local instance] Scenario.calendar

class SingleCoin [NomNow] : Prop where
  cash [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) {k : Case} :
    k.Regular → singlePacket.Cash k 0 Province.actual (Era.strike singlePacket.y.age)

class PairCoin [NomNow] [NomNext] : Prop where
  cash [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) {k : Case} :
    k.Regular ∨ k = .white ∧ (Calendar.slip 0).age = 0 →
    doublePacket.Cash k 0 Province.actual (Era.strike doublePacket.y.age)

class LastCoin [NomNext] [NewStock] : Prop where
  cash [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) {k : Case} :
    k.Regular → tomorrowPacket.Cash k 1 Province.actual (Era.strike tomorrowPacket.y.age)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
