module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstDrawer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTicket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime

/-!
# Assigning the births

We start with two sets of packets:
* slow ones from the split messages of `Drawer`, at center times jΔ;
* ribbon ones for each optical bend, centered at the nominal event time.

To each packet family we assign an offset, an integer number of periods.
Thus we can equivalently index births by launch epoch and packet origin, and
the timing is as in Roster: a slot shortly after the
early printing vertex time, with longitudinal frequency comparable to P
at that vertex.

Construction here (wrapped in `Index`, `Spark`); verification in
`ScheduleAPI` (used by `Shelf`, `Roster`, `Lane`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule

set_option autoImplicit false

noncomputable section

open Packet Stitch Kit

@[expose] public section

/-- Families of ribbon packets (track, bend number). -/
abbrev Track := Port × ℕ

def lens (a : Track) (j : ℤ) : Lens := ⟨a.1, a.2, j⟩

def track (l : Lens) : Track := (l.track, l.index)

/-- Family (slow key, or ribbon family); limited to the finite set `rack`. -/
abbrev Origin := ℕ ⊕ Track

/-- Birth ID: assigned early epoch and family encoded as ℕ. -/
abbrev Slot := ℤ × ℕ

end

public def code : Origin ≃ ℕ := by
  have : Countable Port := Function.Injective.countable
    (f := fun p : Port => (p.gate, p.label))
    (fun _ _ h => Port.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  letI := Encodable.ofCountable Origin
  letI := Denumerable.ofEncodableOfInfinite Origin
  exact Denumerable.eqv Origin

@[expose] public section

variable [Epoch]

def trackSet : ℋ (Finset Track) :=
  Classical.epsilon (fun s => ∀ a, a ∈ s ↔ (lens a 0).Ok)

/-- The split of the slow message, at the tuned knob. -/
def bin : ℋ Drawer.Bin :=
  @Classical.epsilon (ℋ Drawer.Bin) _ (Drawer.Split drawer (msgOn tuned))

variable [Cur]

def rack : Finset Origin := drawer.keys.disjSum trackSet

def keys : Finset ℕ := rack.map code.toEmbedding

def parcel : Origin → Parcel :=
  Sum.elim drawer.parcel fun a => (ticket (lens a 0)).parcel

def paper : Origin → CMsg :=
  Sum.elim bin fun a => (ticket (lens a 0)).letter

def mid : Origin → ℝ :=
  Sum.elim (fun _ => 0) fun a => (lens a 0).t

/-- Ideal launch time (where `L = P` for the unshifted packet). -/
def target (a : Origin) : ℝ :=
  mid a + (Real.log (parcel a).tone - p * Real.log K.val) / rates.κ

/-- Last available epoch (early vertex) on or before target. -/
def offset (a : Origin) : ℤ :=
  ⌊(target a - printTime false) / Δ⌋

def build (i : Slot) : Birth :=
  let a := code.symm i.2
  ⟨parcel a, mid a + mark (i.1 - offset a), earlyTime i.1⟩

def page (i : Slot) : CMsg := paper (code.symm i.2)

/-- ID corresponding to an origin and echo index. -/
def idOf (a : Origin) (j : ℤ) : Slot := (offset a + j, code a)

def pin (l : Lens) : Slot := idOf (.inr (track l)) l.epoch

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule
