module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket

/-!
# Calling the static solver

Effective fields from a metric (bed) and a selection of wave plans,
using the staged WKB expansion `Crown.screen`. A single snapshot
(metric, ledgers, programs) suffices; the value is independent of
spectators and billing arrangements.

This is the ordinary call: it includes no tones, fog or other
decorations one might use to study response or transitions between
calls. The plan has up to three parts, ordered fast to slow:

* pens from a second ticket (e.g., for next year), lite survey,
  no programs;
* optionally, one guest wave packet;
* pens from the main ticket for a specified survey, with
  programs (coat).

The main ticket supplies parameters for the guest and determines
the depth of expansion. The result includes the residual Einstein
density and the effective Hamiltonian (read also as a graph).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Crown

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

/-- Prepare a two-stand plan, with optional guest. -/
def Call.makePlan (menu : Menu) (fast slow : Finset Year.Cell)
    (guest : Bool) : Plan where
  ahead := fast
  guest := if guest then some (D.G.cameo menu) else none
  now := slow
  tail := none

variable [Zoom]

/-- Input bed as complex. -/
abbrev Call.tint (g : Cloth K) : MF :=
  fun x => (g x).map fun r => (r : KC)

/-- The palette and calendar for a static solve. -/
structure Call where
  t : Ticket
  t' : Ticket
  q : Survey
  fast : Finset Year.Cell
  guest : Bool
  slow : Finset Year.Cell

namespace Call

def toVisitor (menu : Menu) (fast slow : Finset Year.Cell)
    (guest : Bool) (g : Single (D.G.dim menu) D.G.seats) :
    Visitor (makePlan menu fast slow guest) := by
  cases guest
  · exact fun h => (Bool.false_ne_true h).elim
  · exact fun _ => g

variable (b : Call)

abbrev visit := b.guest

abbrev issue : D.G.Issue := b.t.filmIssue

abbrev plan : Plan :=
  makePlan b.t.slip.page b.fast b.slow b.guest

abbrev visitor : Visitor b.plan :=
  toVisitor _ _ _ _ b.issue.make

omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [D.G.Maker] in
theorem silent : ¬ b.plan.rings := Bool.false_ne_true

abbrev year := b.t.slip.year

abbrev mile : Counter.Mileage := ⟨b.year, b.t'.slip.year⟩

variable (Λ : K) (l l' : Relay.Ledger K) (coat : Coat K KC) (g : Cloth K)

/-- A stage according to stand. -/
def stage : Stand → Crown.Stage K
  | .ahead => ⟨b.t'.slip.leaflet, b.t'.lobby l' .lite⟩
  | .now => ⟨b.t.slip.leaflet, b.t.lobby l b.q⟩

def ink (q : Coat K KC) : Stand → Coat K KC
  | .ahead => 0
  | .now => q

def card : Card b.plan K KC where
  Λ := Λ
  stage i := b.stage l l' i.stand
  pen i := ink coat i.stand i.cell

abbrev screen : MF × OH :=
  Crown.screen b.silent b.mile (b.card Λ l l' coat) b.visitor (tint g)

abbrev E := (b.screen Λ l l' coat g).1
abbrev H := (b.screen Λ l l' coat g).2

def prize : Prize K KC :=
  Prize.issue g (b.E Λ l l' coat g) (b.H Λ l l' coat g)

variable (t t' : Ticket)

/-- Main call, e.g., for checkpointing. -/
abbrev one : Call :=
  ⟨t, t, .full, ∅, true, cells t.hall.lane .full⟩

/-- Without guest. -/
abbrev plain : Call :=
  ⟨t, t, .full, ∅, false, cells t.hall.lane .full⟩

/-- Looking ahead as well. -/
abbrev two : Call :=
  ⟨t, t', .full, cells t'.hall.lane .lite, true, cells t.hall.lane .full⟩

/-- Fast pens and guest only. -/
abbrev half : Call :=
  ⟨t, t', .full, cells t'.hall.lane .lite, true, ∅⟩

end Call

variable (Λ : K) (t : Ticket) (l : Relay.Ledger K) (t' : Ticket)
  (l' : Relay.Ledger K) (coat : Coat K KC) (g : Cloth K)

abbrev OnePrize := (Call.one t).prize Λ l l coat g
abbrev PlainPrize := (Call.plain t).prize Λ l l coat g
abbrev TwoPrize := (Call.two t t').prize Λ l l' coat g
abbrev HalfPrize := (Call.half t t').prize Λ l l' 0 g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
