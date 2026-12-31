module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Plan

/-!
# Configurations of room calculations

These group the calls for the stationary work in year zero and the
calls for single and paired renewals. See ADS `rell`, `rattach`.

* `Office`: possible geometry inputs for a year, in the above
  calculations. In particular for renewal we can employ a geometry
  designed for an upper region of interest or one for a lower region.
* `Packet`: years to use in a round of calls, as well as reference metrics.
  The years are indicated by the `Crown` stands.

We will put them to use at particular `Case` settings via synthetic
WKB calls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Crown

/-- Use default geometry except for working in the lower region. -/
def Case.survey (k : Case) : Survey :=
  if k.lower then { Survey.full with crop := .lower } else .full

variable [Request] [Design] [Forecast] [Zoom]

/-- Single-year configuration. -/
structure Office extends Ticket where
  hiLedger : K → Relay.Ledger K
  loLedger : K → Relay.Ledger K

namespace Office

/-- No change of ledgers. -/
def one (b : Brochure) : Office := ⟨b.toTicket, b.ledger, b.ledger⟩

variable (o : Office)

def hi : Brochure := ⟨o.toTicket, o.hiLedger⟩
def lo : Brochure := ⟨o.toTicket, o.loLedger⟩

def brochure (k : Case) : Brochure :=
  ⟨o.toTicket, if k.upper then o.hiLedger else o.loLedger⟩

theorem brochure_hi {k : Case} (h : k.upper) : o.brochure k = o.hi := by
  unfold brochure hi
  rw [ite_eq_left h]

theorem brochure_lo {k : Case} (h : k.upper = false) : o.brochure k = o.lo := by
  unfold brochure lo
  rw [ite_eq_right (by simp [h])]

theorem brochure_one (b k) : (one b).brochure k = b := by
  simp [brochure, one]

/-- Freeze the entire ledger at a fixed angle. -/
def pin (v : K) : Office :=
  ⟨o.toTicket, fun _ => o.hiLedger v, fun _ => o.loLedger v⟩

theorem brochure_pin (v k w) :
    ((o.pin v).brochure k).ledger w = (o.brochure k).ledger v := by
  unfold brochure
  split <;> rfl

end Office

/-- Configuration for a round of calls. -/
structure Packet where
  now : Office
  next : Office
  pair : Bool
  sun : K → Cloth K
  tank : K → Cloth K
  wall : K → Cloth K

namespace Packet

variable (p : Packet)

/-- Year indicated by the stand. -/
def source : Stand → Office
  | .now => p.now
  | .ahead => p.next

abbrev y : Slip := p.now.slip

abbrev z : Slip := p.next.slip

abbrev hall : Hall K := p.now.hall

abbrev lam : K := p.hall.lam

abbrev brochure (k : Case) (s : Stand) : Brochure :=
  (p.source s).brochure k

def pivot (k : Case) : K → Cloth K :=
  if k.upper then p.sun else p.tank

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
