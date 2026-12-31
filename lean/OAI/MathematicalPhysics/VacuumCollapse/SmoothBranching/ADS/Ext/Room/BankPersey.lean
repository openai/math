module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankCharter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankWax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory

/-!
# Banking

Funds provided for preparing renewal (`MorningBank`) and
for the yearly solves (`StampBank`, `TripBank`, `TomorrowBank`).
See ADS `rell`, `rattach` respectively.

These include credentials for symmetric effective Einstein operator
calls with optional estimates for sharp motion probes through the
chosen layers. Only the preparation includes waves in the distant
layers of the annulus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Harbor Station Stage Stage.Scenario Relay
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Aperture] [Vista]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom] [Rider]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

structure Packet.Purse (p : Packet) (k : Case) (i : ℤ) (pr : Province) (τ : K → K → Prop) :
    Prop where
  license : p.License k τ
  cash : p.Cash k i pr τ
  lease : p.Lease k Calendar.dw Calendar.slow
  funds : p.Funds k Calendar.dw Calendar.slow
  province : pr.OK
  age : k = .white → p.y.age = 0

end

variable [T.Glide.Early]

class MorningBank : Prop where
  purse {k : Case} :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    k.morning → morningPacket.Purse k 0 ⟨dawnVenueK, dawnHallK⟩ fun _ _ => True
  inner {a} : sector .main a = .inner → a ∈ Silo.cells .main .full →
    ∀ v e x, dawn.hall.d ^ s 630 ≤ dawn.hall.level x →
      (((dawn.lobby .full v).stave a).wing e).chart.pad x ≤ 0
  agrees (x) (hx : 0.03 ≤ dawnHallK.R x ∨ (1 : K) ≤ |x 3|) :
    dawnNom x = dawnVenueK x

variable [AlmanacTables] [RSky.Lamp] [Morn] [Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond]
variable [Script] [Cast]

class StampBank [NomNow] : Prop where
  purse [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) {k : Case} :
    k.Regular → singlePacket.Purse k 0 ⟨venue, hall⟩ (Era.strike singlePacket.y.age)

class TripBank [NomNow] [NomNext] : Prop where
  purse [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) {k : Case} :
    k.Regular ∨ k = .white ∧ (Calendar.slip 0).age = 0 →
    doublePacket.Purse k 0 ⟨venue, hall⟩ (Era.strike doublePacket.y.age)

class TomorrowBank [NomNext] [NewStock] : Prop where
  purse [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) {k : Case} :
    k.Regular → tomorrowPacket.Purse k 1 ⟨venue, hall⟩ (Era.strike tomorrowPacket.y.age)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
