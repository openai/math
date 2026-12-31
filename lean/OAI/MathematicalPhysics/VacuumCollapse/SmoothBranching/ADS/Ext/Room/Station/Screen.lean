module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenTaut

/-!
# Station program and screenings

Interface for the whole stationary solve, including regeneration.

* `DawnLicense`: license a program for the dawn session.
* `DawnShow`: its successful screening; this fixes the preliminary
  stationary solution and the stock passed into the yearly iteration.
* `BoxOffice`: guarantees what the incoming stock buys us (including in
  the first year at the physical Lambda).
* `License`, `Screening`: license a program for each renewal; the
  screenings thereof.

We also use ground solution guarantees; these and end-of-run guarantees
are treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open Stage Silo Ell

/-- The program of a session. -/
structure Program [Zoom] where
  arena : Arena
  load : Cloth K → Cloth K
  reserve : Reservation

/-- Fields to check for regularity against the motion probes at startup.
In use we need motion probes only for dawn and the very first renewal.
-/
structure Watches [Zoom] (r : Probes) (G : Ground K) (S : Cloth K) : Prop where
  source : ∀ a ∈ r, Arc (fun t => S (a t).2)
  gauge : ∀ a ∈ r, Arc (fun t => G.H (a t).2)
  venue : ∀ a ∈ r, Arc (fun t => G.venue (a t).2)

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

structure Reel [Request] [Design] [Block] [Zoom]
    (venue : Cloth K) (scale : K) (g : Cloth K) (gr : Hy (Cloth ℝ)) : Prop where
  models : ModelsOn g gr Set.univ
  tame : TameZ gr (Set.univ : Set (KV 4))
  agrees : ∀ x, (0.38 : K) ≤ |AxK.srad x - 3| → g x = venue x
  drift : Drift venue (fun _ => g) (scale ^ s 799)

/-! ### Dawn -/

variable [Request] [Design] [Forecast] [Block]

def clearanceFee : ℝ := Lane.main.startWt / s 244
def clearance : Hy ℝ := d ^ clearanceFee

abbrev openingYear : Year := ⟨firstMenu, Lane.main.startWt, Lane.startWt_pos _⟩
abbrev opening : Dial := .dawn openingYear

class DawnProgram where
  prog : Program

section
variable [Zoom]

/-- Booking the solve: the load must obey the rules, terrain be
suitable for the corrections, and initial statement true through
the starting price. `S` is the initial source, `seed` the metric used
as a baseline (also the metric from the initial source). -/
structure Booking (d : Dial) (prog : Program) (ground : Hy (Ground ℝ))
    (θ : Hy ℝ) (e : ℝ) (seed : Cloth K) (Λ : K) (S : Cloth K) : Prop where
  rules : Rules d prog.arena seed Λ prog.load
  terrain : Terrain d prog.arena (Ground.shadow ground).h ground θ e
  watches : Watches (prog.arena.probe 0) (Ground.shadow ground) S
  entry : ∀ x ∈ prog.arena.deep 0, x ∈ shell 0.35 →
    Price d.start (S x + prog.load seed x)

end

variable [Backdrop] [Vista]

section
variable [DawnProgram]
open DawnProgram

class DawnLicense : Prop extends Booking opening prog dawnGround clearance clearanceFee
    dawnVenueK 0 dawnGroundK.S where
  reserved : Reserved opening prog.arena dawnVenueK prog.reserve

class DawnShow [DawnStock] [KRespond] [Respond] : Prop where
  session : Session opening prog.arena dawnVenueK dawnGroundK 0 prog.load prog.reserve
    dawnS dawnMist
  reel : Reel dawnVenueK (K.of d) dawnMist (dawnGround.mist 0 DawnStock.S)

end

/-! ### The stock brought into a year -/

variable [Script] [Cast] [DawnStock] [Bell] [AlmanacTables] [KRespond] [Aperture]

def tankWidth [Zoom] (s : Slip) : ℝ :=
  if s.age = 0 then s.x * c 74 else s.old * c 77

open Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

structure Admission [Respond] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Prop where
  base : Warm (tankWidth (slip 0)) ∅ baseMist
  twin : Warm (tankWidth (slip 0)) ∅ twinMist
  baseReel : Reel venue hall.d baseMist (point.baseMist Hand.old)
  twinReel : Reel venue hall.d twinMist (point.twinMist Hand.old)
  close : Price ((slip 0).x * (slip 0).page.v 234.6) (baseMist - twinMist)
  clear : Clear ground hall.lam film.twin twinMist (80 * (slip 0).year.farPay)

/-- Connection to the dawn program (year zero, at the block zoom). -/
structure Premiere [DawnProgram] [Desk] [Desk.Compact] [Scenario] [Hand] : Prop where
  ground_eq : ground = dawnGroundK
  film_eq : film = ⟨dawnS, dawnS⟩
  warm : Warm (tankWidth (slip 0)) (DawnProgram.prog.arena.probe opening.N) twinMist
  close : Price (10^6 * (slip 0).year.farPay) (twinMist - dawnMist)

class BoxOffice [DawnProgram] [Respond] : Prop where
  ticket [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Admission
  premiere [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (slip 0).age = 0 → Premiere

/-! ### Each year -/

class Programmer where
  program [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Program

variable [Programmer]
open Programmer

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev renewal : Dial := .renew (slip 0) (slip 1).year

def worldFee : ℝ := clearanceFee * Calendar.dw
def worldClearance : Hy ℝ :=
  letI : UIdx := world
  clearance

variable [Hand]

/-- The booking for this year. The last clause will help guarantee that
the limit source vanishes through 2.88 (up to the lower Wick overlap). -/
structure ReturnBooking : Prop extends
    Booking renewal program point.ground worldClearance worldFee twinMist hall.lam film.twin where
  no_motion : Desk.Late → program.arena.probe 0 = ∅
  no_reserve : program.reserve = .blank renewal.goal
  inner : ∀ g, Eligible renewal program.arena twinMist renewal.N g →
    ∀ x ∈ shell 0.35, AxK.srad x ≤ 2.881 →
      x ∈ program.arena.deep renewal.N ∧ Price renewal.goal (program.load g x)

end

class License : Prop where
  booking [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → ReturnBooking

class Screening [Respond] [NewStock] : Prop where
  session [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    Session renewal program.arena twinMist ground hall.lam program.load program.reserve
      newS newMist
  reel [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    Reel venue hall.d newMist (point.ground.mist point.hall.lam NewStock.S)

/-! ### What we leave for the next year -/

structure Aftermath [Respond] [NewStock] [Written] [Zoom] [Desk] [Desk.Compact]
    [Scenario] [Hand] : Prop where
  base : ModelsOn twinMist (point.next.baseMist Written.new) Set.univ
  twin : ModelsOn newMist (point.next.twinMist Written.new) Set.univ

class After [Respond] [NewStock] [Written] : Prop where
  shows [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Aftermath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
