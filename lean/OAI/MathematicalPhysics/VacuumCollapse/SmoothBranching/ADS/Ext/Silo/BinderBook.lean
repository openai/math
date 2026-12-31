module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderFan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lamp

/-!
# The tickets actually used in a compact step

Before running even the first step, we can already use the geometry
with our preliminary data. Each step will use two tickets (including
one for the year ahead); the chamber annulus now comes from the
environment and has precise matching to the quiet interior. Importantly,
we can still choose our ticket for the *current* year of the first step
(on main) to be exactly the preliminary one.

See `Binder.Ticket` for the vocabulary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc

open Stage

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]

section Issue

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Consistency with a world, annulus and yearly parameters.
This does not require literally using the actual annulus. -/
structure Issued (i : ℤ) (t : Ticket) : Prop where
  hall : t.hall = arenaK Calendar.lane Calendar.world t.print.hall.ann
  slip : t.slip = Calendar.slip i
  world : Ev (t.print.world = Calendar.world)
  arena : Ev (t.print.hall = Silo.arena Calendar.lane Calendar.world t.print.hall.ann)
  venue : Ev (t.print.venue = @Vista.venue _ _ _ _ _ Calendar.lane Calendar.world)
  year : Ev (t.print.year = Calendar.raw i)

end Issue

/-- Printer data on the ordinary user of a checkpoint (not the first
main step). -/
def imprint [AlmanacTables] (p : Input) : Relay.Print where
  world := p.world
  hall := p.hall
  venue := p.venue
  year := p.almanac

def issue [AlmanacTables] [RSky.Lamp] (p : Input) (g : Cloth ℝ) : Relay.Ledger ℝ where
  nom := g
  graze := if p.lane = .main then RSky.Lamp.raw p.world p.almanac 0 else .blank

/-- The data supplementing the imprint, on the ordinary user of a
checkpoint. -/
def paper [AlmanacTables] [RSky.Lamp] [Warden.Archive] (p : Input) (s : Bus) : Relay.Ledger ℝ :=
  issue p (Warden.Archive.nominal p s)

variable [T.Glide.Early]

def dawnPrint [u : UIdx] : Relay.Print where
  world := u
  hall := dawnHall
  venue := dawnVenue
  year := Dawn.raw .main

def dawnTicket : Ticket := ⟨dawnPrint, dawnHallK, Dawn.slip .main⟩

def dawn : Brochure where
  toTicket := dawnTicket
  ledger _ := { nom := dawnNom, graze := .blank }

variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

def nowTicket : Ticket :=
  letI := Scenario.calendar
  { print := fun [_] =>
      if (Calendar.slip 0).age = 0 ∧ Scenario.lane = .main then dawnPrint
      else imprint Scenario.point
    hall := Scenario.hall
    slip := Calendar.slip 0 }

def nextTicket : Ticket :=
  letI := Scenario.calendar
  { print := fun [_] => imprint Scenario.point.next
    hall := Scenario.hall
    slip := Calendar.slip 1 }

theorem nowTicket_print [UIdx] :
    letI := Scenario.calendar
    (Calendar.slip 0).age ≠ 0 → nowTicket.print = imprint Scenario.point :=
  fun h => ite_eq_right (fun e => h e.1)

theorem nowTicket_lane [UIdx] :
    nowTicket.print.hall.lane = Scenario.lane := by
  unfold nowTicket
  split
  · next h => exact h.2.symm
  · rfl

variable [RSky.Lamp] [Cast] [Hand]

def current [NomNow] : Brochure :=
  letI := Scenario.calendar
  { toTicket := nowTicket
    ledger := fun v =>
      { nom := NomNow.g v
        graze := if (Calendar.slip 0).age = 0 then .blank
          else if Scenario.lane = .main then
            RSky.Lamp.k Scenario.world (Calendar.slip 0) 0
          else .blank } }

def ahead [NomNext] : Brochure :=
  letI := Scenario.calendar
  { toTicket := nextTicket
    ledger := fun v =>
      { nom := NomNext.g v
        graze := if Scenario.lane = .main then
            RSky.Lamp.k Scenario.world (Calendar.slip 1)
              (if (Calendar.slip 0).age = 0 then v else 0)
          else .blank } }

end

/-!
## Central guarantees: binding the geometry to the world and calendar

At dawn and at a step. Besides quantitative scales and margins on
the arena, there are some important compatibilities.

* We use a real "print" of the world in the recipes. It works even
  at a Late step. It can be used for choices that needn't continue
  to a function on the zoomed scalars.
* We can begin our main iteration with the **same** ticket used at
  dawn (even though some of the underlying real data of the chamber
  may have changed; exact compatibility on zoomed fields).
* For nomination, dawn suffices for the first step on main; in
  subsequent steps we have linkage for all the brochure inputs with
  what we read on the incoming checkpoint.
-/

open Ultra ZoomCalc Stage
open Desk Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- The arena with its year margins. -/
structure Conditions (a : Hall K) : Prop where
  coins : a.Coins Calendar.dw
  margin {i : ℤ} (hi : Calendar.Run i) : a.Margin (Calendar.slip i).X (Calendar.slip i).x
  d_le_eta : a.d ≤ a.eta
  s_le_one : a.s ≤ 1
  h_le_s : a.h ≤ a.s

/-- Ticketing integrity at a given offset. -/
structure Edition (i : ℤ) (t : Ticket) (ve : Cloth K) : Prop extends Issued i t where
  link : t.hall.Link t.print.hall
  date : t.slip.toAlmanac.Link t.print.year
  models : ModelsOn ve t.print.venue Set.univ

end

variable [T.Glide.Early]

/-- Arena at dawn. -/
class AirTheory : Prop where
  dawn :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    Conditions dawnHallK
  ticket :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    Edition 0 dawnTicket dawnVenueK

variable [AlmanacTables] [Script]

/-- Arena at a step.

For the early comparisons here the zoom is `Block.zoom`. Recall from
`Scenario.zoom` that we can assume this whenever the desk isn't late. -/
class FrontTheory : Prop where
  conditions [Zoom] [Desk] [Compact] [Scenario] :
    letI := calendar
    Conditions hall
  link [Zoom] [Desk] [Compact] [Scenario] : hall.Link point.hall
  venue_link [Zoom] [Desk] [Compact] [Scenario] :
    ModelsOn venue point.venue Set.univ
  now [Zoom] [Desk] [Compact] [Scenario] :
    letI := calendar
    Edition 0 nowTicket venue
  next [Zoom] [Desk] [Compact] [Scenario] :
    letI := calendar
    Edition 1 nextTicket venue
  hall_dawn [Desk] [Compact] [Scenario] (he : ¬ Late) (hm : Scenario.lane = .main) :
    hall = dawnHallK
  venue_dawn [Desk] [Compact] [Scenario] (he : ¬ Late) (hm : Scenario.lane = .main) :
    venue = dawnVenueK
  ticket_dawn [Desk] [Compact] [Scenario] :
    letI := calendar
    (Calendar.slip 0).age = 0 → Scenario.lane = .main → nowTicket = dawnTicket

variable [RSky.Lamp] [Warden.Archive] [Cast]

/-- The brochure, incoming side. -/
class NowTheory [NomNow] : Prop where
  current_dawn [Desk] [Compact] [Scenario] [Hand] :
    letI := calendar
    (Calendar.slip 0).age = 0 → Scenario.lane = .main → current = dawn
  ledger [Zoom] [Desk] [Compact] [Scenario] [Hand] :
    letI := calendar
    (Calendar.slip 0).age ≠ 0 →
      ∀ v, (current.ledger v).Link (paper point Hand.old)
  ledger_const [Zoom] [Desk] [Compact] [Scenario] [Hand] :
    letI := calendar
    (Calendar.slip 0).age ≠ 0 → ∀ u v, current.ledger u = current.ledger v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
