module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Widget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

/-!
# The combined wave plan on the compact set

Common parameter vocabulary in `Binder.Ticket`. Here we determine cells,
staves, band sizes and footprint scores from those parameters, dispatching
to three sectors:

* D: the innermost layers of the cascade at a quiet rim
* R: relay farther into the chamber, including its far faces
* T: satellite-disk version of the continuation.

We define both the recipes over the zoomed scalars (for the one-step
calculations) and their renderers in ordinary reals (for checkpoints).
Within a packet these describe its entire family of sites, via a stave.
The cells are a static finite set for the layer and lane (and choice of
crop); the realization on that set can involve the year and the world.

Like the apertures, the packet geometry and footprint scores are also
used in truncated surveys: for instance, we won't activate all layers
of the year ahead. For the *scores* we always use the full recipe.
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

/-- Sectors making packet geometry. -/
inductive Sector
  | inner
  | relay
  | disk
  deriving DecidableEq

/-- Sector of a cell. -/
def sector [Request] [Design] (lane : Lane) (a : Year.Cell) : Sector :=
  if a.rank.val < 3 then .inner else if lane = .main then .relay else .disk

section
variable [Request] [Design] {lane : Lane} {a : Year.Cell}

theorem sector_inner : sector lane a = .inner ↔ a.rank.val < 3 := by
  simp [sector, ite_eq_iff]

theorem sector_relay :
    sector lane a = .relay ↔ 3 ≤ a.rank.val ∧ lane = .main := by
  simp [sector, ite_eq_iff]

theorem sector_disk :
    sector lane a = .disk ↔ 3 ≤ a.rank.val ∧ lane ≠ .main := by
  simp [sector, ite_eq_iff]

end

variable [Request] [Design] [Forecast]

/-- Conversion for the private disks. -/
def diskPrint (p : Relay.Print) : T.Disk.Print :=
  ⟨p.world, p.hall, p.venue, p.year⟩

section Plan

variable [Block] [Relay.Press] [T.Disk.Engine]

/-- Ordinary packets. -/
def admits (lane : Lane) (q : Survey) (a : Year.Cell) : Prop :=
  match sector lane a with
  | .inner => a ∈ D.Geo.cells lane ∧ (q.mild → a.rank = 2)
  | .relay => a ∈ Relay.Press.cells q.crop
  | .disk => a ∈ T.Disk.Engine.cells

open Classical in
@[no_expose] def cells (lane : Lane) (q : Survey) : Finset Year.Cell :=
  Finset.univ.filter (admits lane q)

open Classical in
theorem mem_cells {lane : Lane} {q : Survey} {a : Year.Cell} :
    a ∈ cells lane q ↔ admits lane q a :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

section
variable {lane : Lane} {q : Survey} {a : Year.Cell}

theorem mem_cells_inner (h : sector lane a = .inner) :
    a ∈ cells lane q ↔ a ∈ D.Geo.cells lane ∧ (q.mild → a.rank = 2) := by
  simp only [mem_cells, admits, h]

theorem mem_cells_relay (h : sector lane a = .relay) :
    a ∈ cells lane q ↔ a ∈ Relay.Press.cells q.crop := by
  simp only [mem_cells, admits, h]

theorem mem_cells_disk (h : sector lane a = .disk) :
    a ∈ cells lane q ↔ a ∈ T.Disk.Engine.cells := by
  simp only [mem_cells, admits, h]

end

variable [D.Geo.Widget]

/-- The staves of this survey. -/
def Ticket.stave [Zoom] (t : Ticket) (l : Relay.Ledger K) (q : Survey) (a : Year.Cell) :
    Stave K :=
  match sector t.hall.lane a with
  | .inner => D.Geo.Widget.staveK t.print.hall t.print.year q.mild a
  | .relay => Relay.Press.staveK t.print l q.crop a
  | .disk => T.Disk.Engine.staveK (diskPrint t.print) l.nom a

def staveRaw (p : Relay.Print) (l : Relay.Ledger ℝ) (q : Survey) (a : Year.Cell) :
    Stave ℝ :=
  match sector p.hall.lane a with
  | .inner => D.Geo.Widget.stave p.hall p.year q.mild a
  | .relay => Relay.Press.staveRaw p l q.crop a
  | .disk => T.Disk.Engine.stave (diskPrint p) l.nom a

/-- Band for the angular test, per stave. -/
def Ticket.band [Zoom] (t : Ticket) (l : Relay.Ledger K) (q : Survey) (a : Year.Cell) :
    (Fin 4 → K) → K :=
  match sector t.hall.lane a with
  | .inner => fun _ => D.Geo.bandK t.slip
  | .relay => Relay.Press.bandK t.print l q.crop a
  | .disk => fun _ => T.Disk.Engine.bandK (diskPrint t.print) l.nom a

def bandRaw (p : Relay.Print) (l : Relay.Ledger ℝ) (q : Survey) (a : Year.Cell) :
    (Fin 4 → ℝ) → ℝ :=
  match sector p.hall.lane a with
  | .inner => fun _ => D.Geo.band p.year
  | .relay => Relay.Press.bandRaw p l q.crop a
  | .disk => fun _ => T.Disk.Engine.band (diskPrint p) l.nom a

abbrev Brochure.stave [Zoom] (b : Brochure) (q : Survey) (a : Year.Cell) (v : K) :=
  b.toTicket.stave (b.ledger v) q a

abbrev Brochure.band [Zoom] (b : Brochure) (q : Survey) (a : Year.Cell) (v : K) :=
  b.toTicket.band (b.ledger v) q a

end Plan

/-! ## Footprints

`through j` scores the union through rank `j`, i.e. the footprints of
this and faster layers (ADS through-`j` set). Roughly, larger is more
solidly inside. For leakage tests there's also an `envelope`, corresponding
to slightly larger footprints. Here we can just use the through-score for
that of the relay layers. In a disk we fill out the active arena already
at the first chord layer.
-/

section Footprints

def diskScore {F : Type} [Field F] [LinearOrder F] (X : Fin 4 → F) : F :=
  min 20 (max (-20) (20 * (17 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2)))

def mergeScore {F : Type} [Field F] [LinearOrder F] (lane : Lane) (j : ℤ) (X : Fin 4 → F)
    (d r : F) : F :=
  if j < 3 then d else if lane = .main then max d r else diskScore X

variable [D.Geo.Widget] [Relay.Loom]

def Ticket.through [Zoom] (t : Ticket) (l : Relay.Ledger K) (j : ℤ) (X : Fin 4 → K) : K :=
  mergeScore t.hall.lane j X
    ((D.Geo.Widget.flagsK t.print.hall t.print.year).through j X)
    ((Relay.Loom.atlasK t.print l).through j X)

def throughRaw (p : Relay.Print) (l : Relay.Ledger ℝ) (j : ℤ) (X : Fin 4 → ℝ) : ℝ :=
  mergeScore p.hall.lane j X
    ((D.Geo.Widget.flags p.hall p.year).through j X)
    ((Relay.Loom.atlasRaw p l).through j X)

def Ticket.envelope [Zoom] (t : Ticket) (l : Relay.Ledger K) (j : ℤ) (X : Fin 4 → K) : K :=
  mergeScore t.hall.lane j X
    ((D.Geo.Widget.flagsK t.print.hall t.print.year).envelope j X)
    ((Relay.Loom.atlasK t.print l).through j X)

def envelopeRaw (p : Relay.Print) (l : Relay.Ledger ℝ) (j : ℤ) (X : Fin 4 → ℝ) : ℝ :=
  mergeScore p.hall.lane j X
    ((D.Geo.Widget.flags p.hall p.year).envelope j X)
    ((Relay.Loom.atlasRaw p l).through j X)

abbrev Brochure.through [Zoom] (b : Brochure) (j : ℤ) (v : K) :=
  b.toTicket.through (b.ledger v) j

abbrev Brochure.envelope [Zoom] (b : Brochure) (j : ℤ) (v : K) :=
  b.toTicket.envelope (b.ledger v) j

end Footprints
end

/-! ## Rendering cumulative scores -/

open Ultra ZoomCalc Stage

variable [Zoom]

theorem diskScore_models : Models (diskScore (F := K)) diskScore := by
  intro x _ y h
  have c := Reads.ofNat (A := K) 20
  refine c.min (c.neg.max (c.mul ?_))
  have q (i : Fin 4) := (h.apply i).pow 2
  exact (((Reads.ofNat 17).sub (q 1)).sub (q 2)).sub (q 3)

variable [Request] [Design] [Forecast] [D.Geo.Widget] [Relay.Loom]

theorem Ticket.through_models (t : Ticket)
    (lane : ∀ [UIdx], t.print.hall.lane = t.hall.lane)
    {l : Relay.Ledger K} {r : Hy (Relay.Ledger ℝ)}
    (flags : (D.Geo.Widget.flagsK t.print.hall t.print.year).Renders
      (D.Geo.Widget.flags t.print.hall t.print.year))
    (atlas : t.hall.lane = .main →
      (Relay.Loom.atlasK t.print l).Link (Relay.Loom.atlasRaw t.print r)) (j : ℤ) :
    Models (t.through l j) (throughRaw t.print r j) := by
  intro x hx y h
  simp only [through, throughRaw, mergeScore, lane]
  have a := flags.through j hx h
  by_cases hj : j < 3
  · simpa only [ite_eq_left hj] using a
  by_cases hl : t.hall.lane = .main
  · simpa only [ite_eq_right hj, ite_eq_left hl] using a.max ((atlas hl).through j hx h)
  simpa only [ite_eq_right hj, ite_eq_right hl] using diskScore_models hx h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
