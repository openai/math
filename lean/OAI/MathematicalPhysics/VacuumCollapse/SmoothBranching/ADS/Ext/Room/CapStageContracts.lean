module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCapStageChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastHush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PairReservation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Cash

/-!
# Station at dawn and on return

See ADS `rell`, `rattach`. Results for the effective operator in a
stationary session. In particular earnings toward the (actual, not
blended) effective density, breadth through the bands, conormal
regularity, validity toward the next year, and integration with the
reservation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crew Station

open Ext.Stage Radial.Stage Silo Ell Relay

variable [Request] [Design] [Forecast] [Block]

section Morning

variable [Backdrop] [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [D.Geo.Widget] [Press] [Loom] [T.Disk.Engine]
variable [Grain] [Beacon] [Facia]
variable [Pairs.Registry]

namespace CapStage

/-- Face through the *upper* chamber, on the dawn waste ladder. -/
abbrev face := Jetty.Face Silo.dawn (upper bandOf).region

abbrev pipe : Banks.Pipe := ⟨T.sZ, K.real Grain.ep, K.real Grain.p⟩

abbrev pledge : Station.Reservation :=
  ⟨Pairs.fee, Pairs.vault, pipe.ribbon⟩

abbrev requests := WD bandOf (hush dawnHallK (Dawn.slip .main))

end CapStage

variable [Inset] [Pen.Press] [Pen.Chief] [DawnStock] [KRespond]
open CapStage

/-! ## The matinee -/

class Matinee [DawnProgram] : Prop where
  probe : DawnProgram.prog.arena.probe = requests
  reserve : DawnProgram.prog.reserve = pledge

  showing :
    DawnResult ((morningPacket.docket .dawn).office 0)
      pledge face (requests opening.N) dawnVenueK dawnS dawnMist

  /-- Credit toward the crisp operator in the polar chamber. -/
  assist {x} : x ∈ (polar bandOf.p).region → ∀ v,
    Price opening.goal (
      ((morningPacket.docket .crisp).office 0).eff (static dawnMist) (v,x) -
      ((morningPacket.docket .dawn).office 0).eff (static dawnMist) (v,x))

  /-- Points where the pledge has no effect and the dawn station
  achieves a vacuum through the claim. -/
  awake {j} : j ≤ 9 → ∀ {x}, x ∈ face j → x ∉ pipe.ribbon opening.N →
    ∀ {U}, x ∈ U → Avg.Wide openingYear.B0 U → ∀ v,
    (let d := morningPacket.docket .dawn
     ∀ s a, a ∈ d.cells s → Marshal.Expired ((d.lobby s v).stave a) U) →
    Price (claim j) (dawnS x)

  enters {x} :
    Silo.dawn.hall.d ^ s 630 ≤ Silo.dawn.hall.level x → Silo.dawn.hall.off x ≤ 0.8 →
    (Silo.dawn.atlas 0).through 8 x ≤ 17.5 → x ∈ face 9
  ribbon : pipe.ribbon opening.N ⊆ pipe.rect 0.221 0.662

  /-- Enough for the pilot band. -/
  band : ∀ x ∈ shell 0.34, 0.9 * bandOf.rho x ≤ bandOf.z x →
    Price opening.goal (dawnS x)
  band_probe : bandOf.probes 0 ⊆ DawnProgram.prog.arena.probe opening.N

end Morning

/-! ## Return -/

namespace CapStage

variable [Grain] [Loom] [Zoom]

/-- Motion in a year. -/
def calls (b : Brochure) : Roger :=
  if b.slip.age = 0 then
    (lower b.hall.s (K.real Grain.p) (b.twin 0 7.2)).probes
  else ∅

end CapStage

open CapStage Stage.Scenario

variable [Backdrop] [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [D.Geo.Widget] [Press] [T.Disk.Engine]
variable [Grain] [Loom] [Facia]
variable [Inset] [Pen.Press] [Pen.Chief] [DawnStock] [KRespond]
variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed] [Script] [Cast]

attribute [local instance] Scenario.calendar
open Calendar (slip)

/-- At turn of year. -/
class Trunk [NomNow] : Prop where
  showing [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → let b := singlePacket.now.lo
    Stationed ((singlePacket.docket .slate).office 0) (b.treat 0 8) 0.35
      (tankWidth (slip 0)) arrival (calls b) twinMist

/-- After through-wall effort in the year. -/
class Noontime [NomNow] [NomNext] [NewStock] : Prop where
  showing [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → let b := doublePacket.now.lo
    Stationed ((doublePacket.docket .slate).office 0) (b.treat 0 7.8) 0.36
      (2 * renewal.first) renewal.goal (calls b) newMist
  close [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Price closer (newMist - twinMist)

namespace CapStage

class Wrap [NomNext] [NewStock] : Prop where
  showing [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → let b := tomorrowPacket.now.lo
    Stationed ((tomorrowPacket.docket .slate).office 0) (b.treat 0 9) 0.36
      (tankWidth (slip 1)) returnPay ∅ newMist

end CapStage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
