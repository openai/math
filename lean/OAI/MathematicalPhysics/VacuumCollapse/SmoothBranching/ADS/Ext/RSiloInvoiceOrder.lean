module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Operands

/-!
# Billing an order

We can go between:

* naming receipts according to the whole tune — nested billing,
  shifting clocks in branching;
* ledgers restricted to certain years and certain cells.

`Order` contains the information both for the receipts and
for making the ledgers, including the programs used for the pens.
If it is stable (the panels only vary with tone clocks), we can
compute the bill at a packet boundary not including tones as
exactly the bill of the restricted ledger. This prepares the
horizontal operations — on invoices between solves.

Here also are the operations for making an order from operands,
and for making a ledger directly for the simpler screen calls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Crown.Plan

open Set

variable [Request] [Design] (p : Plan)

/-! ## Bare cuts -/

/-- All packets before the tones. -/
def bare : Set p.tune.Packet :=
  {a | ∀ h : p.rings, a < (p.toneSeat h).packet}

/-- A cut without tones. -/
def FullCut (s : Set p.tune.Packet) : Prop :=
  IsLowerSet s ∧ s ⊆ p.bare

theorem lower_bare : IsLowerSet p.bare :=
  fun _ _ hab hb h => hab.trans_lt (hb h)

theorem bare_bare : p.FullCut p.bare :=
  ⟨p.lower_bare, Subset.rfl⟩

theorem pen_bare (i : p.Leaf) : i.seat.packet ∈ p.bare := i.lt_tone

theorem guest_bare (h) : (p.guestSeat h).packet ∈ p.bare := guest_lt_tone h

theorem tone_not_bare (h) : (p.toneSeat h).packet ∉ p.bare :=
  fun hx => lt_irrefl _ (hx h)

theorem FullCut.no_tone {p : Plan} {s} (hs : p.FullCut s) (h) : (p.toneSeat h).packet ∉ s :=
  fun hx => p.tone_not_bare h (hs.2 hx)

theorem bare_Iio (h : p.rings) : p.bare = Iio (p.toneSeat h).packet :=
  ext fun _ => ⟨fun hx => hx h, fun hx _ => hx⟩

theorem bare_univ (h : ¬p.rings) : p.bare = univ :=
  eq_univ_of_forall fun _ hr => (h hr).elim

/-! ### Through a selection of this year's cells -/

variable (U : Set Year.Cell)

/-- Cut: all ahead, the guest if present, and now cells in `U`.
Bare when `U` is lower. -/
def through : Set p.tune.Packet :=
  p.packetCases (fun _ => Prop) (fun i => i.stand = .ahead ∨ i.cell ∈ U)
    (fun _ => True) (fun _ => False)

theorem pen_through (i : p.Leaf) :
    i.seat.packet ∈ p.through U ↔ i.stand = .ahead ∨ i.cell ∈ U :=
  (p.packetCases_pen (fun _ => Prop) _ _ _ i).to_iff

theorem guest_through (h) : (p.guestSeat h).packet ∈ p.through U :=
  (p.packetCases_guest (fun _ => Prop) _ _ _ h).mpr trivial

theorem tone_not_through (h) : (p.toneSeat h).packet ∉ p.through U :=
  (p.packetCases_tone (fun _ => Prop) _ _ _ h).mp

theorem through_bare : p.through U ⊆ p.bare := by
  intro a ha h
  exact lt_of_le_of_ne (p.le_tone h a) fun e => p.tone_not_through U h (e ▸ ha)

variable {U}

theorem bare_through (hu : IsLowerSet U) : p.FullCut (p.through U) := by
  refine ⟨?_, p.through_bare U⟩
  intro b a hab hb
  rcases hab.eq_or_lt with e | lt
  · exact e ▸ hb
  have ha := p.lower_bare hab (p.through_bare U hb)
  cases a using p.packetCases with
  | pen i =>
    refine (p.pen_through ..).mpr ?_
    cases b using p.packetCases with
    | pen j =>
      have hij := Leaf.packet_mono.lt_iff_lt.mp lt
      rcases (Leaf.stand_le hij.le).eq_or_lt with e | h
      · exact ((p.pen_through ..).mp hb).imp (e.trans ·) (hu ((Leaf.lt_iff_cell e).mp hij).le)
      · exact .inl (Stand.lt_iff.mp h).1
    | guest => exact .inl (Leaf.lt_guest_iff.mp lt)
    | tone => exact (p.tone_not_through _ _ hb).elim
  | guest => exact p.guest_through ..
  | tone => exact (p.tone_not_bare _ ha).elim

/-- Through ranks less than `j` this year. -/
abbrev beforeRank (j : Year.Rank) :=
  p.through {a | a.rank < j}

theorem bare_beforeRank (j) : p.FullCut (p.beforeRank j) :=
  p.bare_through fun _ _ hab hb => (Year.Cell.rank_le hab).trans_lt hb

/-! ### Slicing the cells by a cut -/

open Classical in
/-- Cells from one stand, through those whose packet is in the cut. -/
def slice (s : Set p.tune.Packet) (w : Stand) : Finset Year.Cell :=
  (p.cells w).filter fun a =>
    ∃ h, (⟨w, a, h⟩ : p.Leaf).seat.packet ∈ s

theorem mem_slice {s w a} :
    a ∈ p.slice s w ↔ ∃ h, (⟨w, a, h⟩ : p.Leaf).seat.packet ∈ s := by
  classical
  rw [slice, Finset.mem_filter]
  exact ⟨And.right, fun k => ⟨k.choose, k⟩⟩

theorem slice_subset {s w} : p.slice s w ⊆ p.cells w :=
  fun _ h => (p.mem_slice.mp h).choose

theorem slice_packet {s w a} (h : a ∈ p.slice s w) :
    (⟨w, a, p.slice_subset h⟩ : p.Leaf).seat.packet ∈ s :=
  (p.mem_slice.mp h).choose_spec

theorem Leaf.slice_iff {p : Plan} (i : p.Leaf) {s} :
    i.cell ∈ p.slice s i.stand ↔ i.seat.packet ∈ s :=
  ⟨p.slice_packet, fun h => p.mem_slice.mpr ⟨i.mem, h⟩⟩

theorem slice_bare (w) : p.slice p.bare w = p.cells w :=
  p.slice_subset.antisymm fun _ h => p.mem_slice.mpr ⟨h, p.pen_bare _⟩

theorem slice_through_ahead (U) : p.slice (p.through U) .ahead = p.ahead :=
  p.slice_subset.antisymm fun _ h => p.mem_slice.mpr ⟨h, (p.pen_through ..).mpr (.inl rfl)⟩

theorem slice_through_now (P : Year.Cell → Prop) [DecidablePred P] :
    p.slice (p.through {a | P a}) .now = p.now.filter P := by
  apply Finset.ext
  intro a
  rw [mem_slice, Finset.mem_filter]
  refine ⟨?_, fun h => ⟨h.1, (p.pen_through ..).mpr (.inr h.2)⟩⟩
  rintro ⟨h, k⟩
  exact ⟨h, ((p.pen_through ..).mp k).resolve_left (by simp)⟩

/-! ### Clock agreement -/

variable [ZoomCalc.Zoom]

/-- Same tone clocks. -/
def Together (θ θ' : Clocks p.tune.key) : Prop :=
  ∀ h j, θ (p.toneNote h j) = θ' (p.toneNote h j)

theorem together_update {a} (ha : a ∈ p.tune.cut p.bare) (θ z) :
    p.Together (Function.update θ a z) θ :=
  fun h _ => Function.update_of_ne
    (Tune.Item.lt_of_packet (ha h)).ne' _ _

theorem together_all (h : ¬p.rings) (θ θ') : p.Together θ θ' :=
  fun hr => (h hr).elim

theorem together_iff {θ θ'} :
    p.Together θ θ' ↔ ∀ a ∉ p.tune.cut p.bare, θ a = θ' a := by
  refine ⟨?_, fun h hr j => h _ (p.tone_not_bare hr)⟩
  intro h a ha
  cases a using p.noteCases with
  | pen => exact (ha (p.pen_bare _)).elim
  | guest => exact (ha (p.guest_bare _)).elim
  | tone => exact h ..

theorem Together.refl (θ) : p.Together θ θ := fun _ _ => rfl

variable {p} {θ θ' θ'' : Clocks p.tune.key}

theorem Together.symm (h : p.Together θ θ') : p.Together θ' θ :=
  fun r j => (h r j).symm

theorem Together.trans (h : p.Together θ θ') (k : p.Together θ' θ'') :
    p.Together θ θ'' :=
  fun r j => (h r j).trans (k r j)

end Crown.Plan
end

namespace Invoice

open Crown Pen ZoomCalc
open Score hiding Ink
open Set

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Ordering receipts and ledgers -/

/-- Supply receipts for the guest and for the tones. -/
structure Riders (p : Plan) where
  guest (h : p.visits) : Receipt (Fin p.cameo.keys)
  tone (h : p.rings) (j : Fin p.tone.notes) (θ : Clocks p.tune.key) :
    Receipt (p.tune.key (p.toneNote h j))

/-- Add panel data. -/
structure Order (p : Plan) extends Riders p where
  panel : p.Leaf → Clocks p.tune.key → Panel

/-- Guest receipts if used. -/
abbrev Visit (p : Plan) := p.visits → Receipt (Fin p.cameo.keys)

def Riders.quiet {p : Plan} (h : ¬p.rings) (visit : Visit p) : Riders p where
  guest := visit
  tone hr := (h hr).elim

/-- Guest section of the ledger. -/
abbrev Ledger.visit (p : Plan) (v : Visit p) : Ledger :=
  if h : p.visits then [.guest p.cameo.keys (v h)] else []

/-- Full ledger at a plan, given guest and panels. -/
def Ledger.collection {p : Plan} (v : Visit p) (f : p.Leaf → Panel) : Ledger :=
  Ledger.cells p.ahead (fun a ha => .pen (f ⟨.ahead, a, ha⟩)) ++
    Ledger.visit p v ++
    Ledger.cells p.now (fun a ha => .pen (f ⟨.now, a, ha⟩))

namespace Order

variable {p : Plan} (o : Order p)

/-- Whole ledger (through the ordinary packets). -/
def ledger (θ : Clocks p.tune.key) : Ledger :=
  Ledger.collection o.guest (fun i => o.panel i θ)

open Classical in
def takeGuest (s : Set p.tune.Packet) : Ledger :=
  if h : p.visits then
    if (p.guestSeat h).packet ∈ s then [.guest _ (o.guest h)] else []
  else []

abbrev takeStand (s : Set p.tune.Packet) (w : Stand) (θ : Clocks p.tune.key) : Ledger :=
  Ledger.cells (p.slice s w)
    (fun a ha => .pen (o.panel ⟨w, a, p.slice_subset ha⟩ θ))

/-- Ledger restricted to a bare cut. -/
def take (s : Set p.tune.Packet) (θ : Clocks p.tune.key) : Ledger :=
  o.takeStand s .ahead θ ++ o.takeGuest s ++ o.takeStand s .now θ

theorem takeGuest_eq {s} (h : ∀ hv, (p.guestSeat hv).packet ∈ s) :
    o.takeGuest s = Ledger.visit p o.guest := by
  simp [takeGuest, Ledger.visit, h]

theorem take_bare (θ) : o.take p.bare θ = o.ledger θ :=
  congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·)
      (Ledger.cells_congr (p.slice_bare .ahead) (fun _ _ _ => rfl))
      (o.takeGuest_eq p.guest_bare))
    (Ledger.cells_congr (p.slice_bare .now) (fun _ _ _ => rfl))

theorem take_through (P : Year.Cell → Prop) [DecidablePred P] (θ) :
    o.take (p.through {a | P a}) θ =
      Ledger.cells p.ahead (fun a ha => .pen (o.panel ⟨.ahead, a, ha⟩ θ)) ++
        Ledger.visit p o.guest ++
        Ledger.cells (p.now.filter P)
          (fun a ha => .pen (o.panel ⟨.now, a, (Finset.mem_filter.mp ha).1⟩ θ)) :=
  congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·)
      (Ledger.cells_congr (p.slice_through_ahead _) (fun _ _ _ => rfl))
      (o.takeGuest_eq (p.guest_through _)))
    (Ledger.cells_congr (p.slice_through_now _) (fun _ _ _ => rfl))

/-- At this cut all panels are independent of clocks. -/
def Constant (s : Set p.tune.Packet) : Prop :=
  ∀ i : p.Leaf, i.seat.packet ∈ s → ∀ θ θ', o.panel i θ = o.panel i θ'

/-- All panels only vary with tone clocks. -/
def Stable : Prop :=
  ∀ i θ θ', p.Together θ θ' → o.panel i θ = o.panel i θ'

/-! ### Enumerating the jobs -/

section

/-- Ledger-producing job. -/
private inductive Job (p : Plan)
  | pen (i : p.Leaf)
  | guest (h : p.visits)

private abbrev Job.packet : Job p → p.tune.Packet
  | .pen i => i.seat.packet
  | .guest h => (p.guestSeat h).packet

private abbrev write (θ : Clocks p.tune.key) : Job p → Entry
  | .pen i => .pen (o.panel i θ)
  | .guest h => .guest p.cameo.keys (o.guest h)

omit [Forecast] [Zoom]

variable (s : Set p.tune.Packet)

private def pens (w : Stand) : List (Job p) :=
  sortedMap (p.slice s w)
    (fun a ha => .pen ⟨w, a, p.slice_subset ha⟩)

open Classical in
private def guests : List (Job p) :=
  if h : p.visits then
    if (p.guestSeat h).packet ∈ s then [.guest h] else []
  else []

private def jobs : List (Job p) :=
  pens s .ahead ++ guests s ++ pens s .now

private theorem mem_guests {j : Job p} :
    j ∈ guests s ↔ ∃ h, (p.guestSeat h).packet ∈ s ∧ j = .guest h := by
  unfold guests
  split
  · rename_i h
    rw [exists_prop_of_true h]
    split <;> simp [*]
  · simp [*]

private theorem mem_jobs {j : Job p} : j ∈ jobs s ↔ j.packet ∈ s := by
  rw [jobs, List.mem_append, List.mem_append, pens, pens,
    sortedMap.mem, sortedMap.mem, mem_guests]
  constructor
  · rintro ((⟨a, ha, rfl⟩ | ⟨h, h', rfl⟩) | ⟨a, ha, rfl⟩)
    · exact p.slice_packet ha
    · exact h'
    · exact p.slice_packet ha
  · intro h
    cases j with
    | pen i =>
      have hm := i.slice_iff.mpr h
      rcases i with ⟨_ | _, a, ha⟩
      · exact .inl (.inl ⟨_, hm, rfl⟩)
      · exact .inr ⟨_, hm, rfl⟩
    | guest => exact .inl (.inr ⟨_, h, rfl⟩)

private theorem pairwise_jobs :
    (jobs s).Pairwise (fun a b => a.packet < b.packet) := by
  have hp (w) : (pens s w).Pairwise (fun a b => a.packet < b.packet) :=
    sortedMap.pairwise fun _ _ _ _ l =>
      Plan.Leaf.packet_mono ((Plan.Leaf.lt_iff_cell (by rfl)).mpr l)
  have hg : (guests s).Pairwise (fun a b => a.packet < b.packet) := by
    unfold guests
    split
    · split <;> simp
    · exact .nil
  rw [jobs, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hp _, hg, ?_⟩, hp _, ?_⟩
  · simp only [pens, sortedMap.mem, mem_guests]
    rintro _ ⟨_, _, rfl⟩ _ ⟨h, _, rfl⟩
    exact Plan.Leaf.lt_guest h rfl
  · simp only [List.mem_append, pens, sortedMap.mem, mem_guests]
    rintro _ (⟨_, _, rfl⟩ | ⟨h, _, rfl⟩) _ ⟨_, _, rfl⟩
    · exact Plan.Leaf.packet_mono (Plan.Leaf.lt_of_stand (Stand.lt_iff.mpr ⟨rfl, rfl⟩))
    · exact Plan.Leaf.guest_lt h rfl

private def Covers (l : List (Job p)) : Prop :=
  ∀ a, a ∈ s ↔ ∃ j ∈ l, j.packet = a

private theorem covers_jobs (h : p.FullCut s) : Covers s (jobs s) := by
  intro a
  refine ⟨fun ha => ?_, by rintro ⟨j, hj, rfl⟩; exact (mem_jobs s).mp hj⟩
  cases a using p.packetCases with
  | pen i => exact ⟨.pen i, (mem_jobs s).mpr ha, rfl⟩
  | guest hv => exact ⟨.guest hv, (mem_jobs s).mpr ha, rfl⟩
  | tone hr => exact (h.no_tone hr ha).elim

variable {s}

private theorem Covers.last {l j}
    (c : Covers s (l ++ [j])) (h : IsLowerSet s) (lt : ∀ i ∈ l, i.packet < j.packet) :
    s = Iic j.packet ∧ Covers (Iio j.packet) l := by
  have hj : j.packet ∈ s := (c _).mpr ⟨_, by simp, rfl⟩
  unfold Covers at c
  simp only [List.mem_append, List.mem_singleton] at c
  constructor
  · refine Subset.antisymm ?_ (fun _ ha => h ha hj)
    intro a ha
    rcases (c a).mp ha with ⟨i, hi | rfl, rfl⟩
    · exact (lt i hi).le
    · exact self_mem_Iic
  · intro a
    refine ⟨fun ha => ?_, by rintro ⟨_, hi, rfl⟩; exact lt _ hi⟩
    rcases (c a).mp (h (le_of_lt ha) hj) with ⟨i, hi | rfl, rfl⟩
    · exact ⟨i, hi, rfl⟩
    · exact (lt_irrefl i.packet ha).elim

end

private theorem take_jobs (s θ) : o.take s θ = (jobs s).map (o.write θ) := by
  have hg : o.takeGuest s = (guests s).map (o.write θ) := by
    unfold takeGuest guests
    split
    · split <;> rfl
    · rfl
  rw [take, jobs, List.map_append, List.map_append, hg, pens, pens,
    sortedMap.map, sortedMap.map]

/-! ### Membership and invariance -/

variable {o} {s : Set p.tune.Packet} {θ θ' : Clocks p.tune.key}

theorem mem_take {e : Entry} :
    e ∈ o.take s θ ↔
      (∃ i : p.Leaf, i.seat.packet ∈ s ∧ e = .pen (o.panel i θ)) ∨
      (∃ h, (p.guestSeat h).packet ∈ s ∧ e = .guest _ (o.guest h)) := by
  rw [take_jobs, List.mem_map]
  simp only [mem_jobs]
  constructor
  · rintro ⟨(i|h), hm, rfl⟩
    · exact .inl ⟨i, hm, rfl⟩
    · exact .inr ⟨h, hm, rfl⟩
  · rintro (⟨i, hm, rfl⟩ | ⟨h, hm, rfl⟩)
    · exact ⟨.pen i, hm, rfl⟩
    · exact ⟨.guest h, hm, rfl⟩

theorem mem_ledger {e : Entry} :
    e ∈ o.ledger θ ↔
      (∃ i, e = .pen (o.panel i θ)) ∨ (∃ h, e = .guest _ (o.guest h)) := by
  simp only [← take_bare, mem_take, Plan.pen_bare, Plan.guest_bare, true_and]

theorem take_subset : o.take s θ ⊆ o.ledger θ := by
  intro e he
  rcases mem_take.mp he with ⟨i, _, rfl⟩ | ⟨h, _, rfl⟩
  · exact mem_ledger.mpr (.inl ⟨i, rfl⟩)
  · exact mem_ledger.mpr (.inr ⟨h, rfl⟩)

private theorem Stable.write (h : o.Stable) (e : p.Together θ θ') :
    o.write θ = o.write θ' :=
  funext fun
  | .pen i => congrArg Entry.pen (h i _ _ e)
  | .guest _ => rfl

theorem Stable.take (h : o.Stable) (s) (e : p.Together θ θ') :
    o.take s θ = o.take s θ' := by
  rw [take_jobs, take_jobs, h.write e]

theorem Stable.ledger (h : o.Stable) (e : p.Together θ θ') :
    o.ledger θ = o.ledger θ' := by
  rw [← take_bare, ← take_bare]
  exact h.take _ e

theorem Constant.take (h : o.Constant s) (θ θ') :
    o.take s θ = o.take s θ' := by
  rw [take_jobs, take_jobs]
  refine List.map_congr_left ?_
  intro j hj
  cases j with
  | pen => exact congrArg Entry.pen (h _ ((mem_jobs s).mp hj) θ θ')
  | guest => rfl

/-! ### Validity through ordinary packets -/

variable [Press] [Chief] (o)

/-- Valid for all bare cuts. Doesn't require anything of tone receipts. -/
structure Valid (W : World) : Prop where
  stable : o.Stable
  panel (i θ) : (o.panel i θ).Valid W
  guest (h) : (o.guest h).pilot.Firm W univ

variable {o} {W V : World}

theorem Valid.weaken (h : o.Valid W) (k : W.Refines V) : o.Valid V :=
  ⟨h.stable, fun _ _ => (h.panel ..).weaken k, fun _ => (h.guest _).weaken k⟩

theorem Valid.ledger (h : o.Valid W) (θ) : (o.ledger θ).Valid W := by
  intro e he
  rcases mem_ledger.mp he with ⟨i, rfl⟩ | ⟨k, rfl⟩
  · exact h.panel i θ
  · exact h.guest k

theorem Valid.take (h : o.Valid W) (s θ) : (o.take s θ).Valid W :=
  fun _ he => h.ledger θ _ (take_subset he)

/-! ### Receipts -/

variable (o)

/-- Receipts at a leaf, at the given shifts. -/
def pen (i : p.Leaf) : (n : Fin 3) → Clocks p.tune.key → Receipt (p.tune.key (i.seat.note n))
  | 0, θ => (o.panel i θ).hard (θ i.seat.tile 0) (θ i.seat.mask 0)
  | 1, θ => (o.panel i θ).mask (θ i.seat.tile 0)
  | 2, θ => (o.panel i θ).tile

/-- The receipts supplied by this order. -/
def receipts : Receipts p.tune :=
  p.noteCases (fun a => Clocks p.tune.key → Receipt (p.tune.key a))
    o.pen (fun h _ => o.guest h) o.tone

theorem receipts_pen (i : p.Leaf) (n) :
    o.receipts (i.seat.note n) = o.pen i n :=
  p.noteCases_pen _ _ _ _ i n

theorem receipts_guest (h θ) : o.receipts (p.guestNote h) θ = o.guest h := by
  rw [receipts, Plan.noteCases_guest]

theorem receipts_tone (h j) : o.receipts (p.toneNote h j) = o.tone h j := by
  rw [receipts, Plan.noteCases_tone]

theorem receipts_hard (i : p.Leaf) (θ) :
    o.receipts i.seat.hard θ = (o.panel i θ).hard (θ i.seat.tile 0) (θ i.seat.mask 0) :=
  congrFun (o.receipts_pen i 0) θ

theorem receipts_mask (i : p.Leaf) (θ) :
    o.receipts i.seat.mask θ = (o.panel i θ).mask (θ i.seat.tile 0) :=
  congrFun (o.receipts_pen i 1) θ

theorem receipts_tile (i : p.Leaf) (θ) :
    o.receipts i.seat.tile θ = (o.panel i θ).tile :=
  congrFun (o.receipts_pen i 2) θ

theorem receipts_pen_test {i : p.Leaf} {P : Bill.Test} (h : (o.panel i θ).All P)
    (n : Fin 3) : P (o.receipts (i.seat.note n) θ) := by
  rw [receipts_pen]
  rcases show n = 0 ∨ n = 1 ∨ n = 2 from by omega with rfl | rfl | rfl
  · exact h.hard _ _
  · exact h.mask _
  · exact h.tile

/-! ### Billing through a bare cut -/

variable {o}

/-- One note. -/
private theorem step (a : p.tune.Note) {r} {f : Clock (p.tune.key a) → Bill}
    (hr : o.receipts a θ = r)
    (hb : ∀ z, o.receipts.bill (Iio a) (Function.update θ a z) = f z) :
    o.receipts.bill (Iic a) θ = .push _ r f := by
  rw [Receipts.bill_Iic]
  exact congrArg₂ (Bill.push _) hr (funext hb)

/-- One job. In peeling through its notes we shift clocks, but no
tones. So the earlier bill can be taken independent of those shifts. -/
private theorem post (h : o.Stable) (j : Job p) {b : Bill}
    (hb : ∀ θ', p.Together θ' θ → o.receipts.bill j.packet.pre θ' = b) :
    o.receipts.bill j.packet.post θ = (o.write θ j).push b := by
  cases j with
  | guest v =>
    let a := p.guestNote v
    let g := (p.guestSeat v).packet
    have e₀ : g.pre = Iio a := g.eq_pre_note _ rfl
    have e₁ : g.post = Iic a := g.eq_post_note _ rfl
    rw [e₀] at hb
    rw [e₁]
    exact step a (o.receipts_guest v θ)
      (fun z => hb _ (p.together_update (p.guest_bare v) _ _))
  | pen i =>
    have together (a) := p.together_update (a := i.seat.note a) (p.pen_bare i)
    rw [i.seat.pre_hard] at hb
    rw [i.seat.post_tile]
    refine step i.seat.tile (o.receipts_tile ..) fun ct => ?_
    have ht := together 2 θ ct
    rw [← i.seat.mask_tile]
    refine step i.seat.mask ?_ fun cm => ?_
    · rw [receipts_mask, h _ _ _ ht, Function.update_self]; rfl
    have hm := (together 1 _ cm).trans ht
    rw [← i.seat.hard_mask]
    refine step i.seat.hard ?_ fun ch => hb _ ((together 0 _ ch).trans hm)
    rw [receipts_hard, h _ _ _ hm, Function.update_self,
      Function.update_of_ne i.seat.mask_lt_tile.ne', Function.update_self]
    rfl

/-- For any ordered jobs covering a cut. -/
private theorem jobs_bill (h : o.Stable) {l}
    (pw : List.Pairwise (fun a b : Job p => a.packet < b.packet) l)
    (hs : IsLowerSet s) (c : Covers s l) (θ) :
    o.receipts.bill (p.tune.cut s) θ = Ledger.bill (l.map (o.write θ)) := by
  induction l using List.reverseRecOn generalizing s θ with
  | nil =>
    have : s = ∅ := Set.ext fun a => by simp [c a]
    rw [this, Tune.cut_empty, Receipts.bill_empty]
    rfl
  | append_singleton l j ih =>
    obtain ⟨pw, _, lt⟩ := List.pairwise_append.mp pw
    obtain ⟨e, pre⟩ := c.last hs (fun i hi => lt i hi j (by simp))
    rw [e, List.map_append, List.map_singleton, Ledger.bill_append]
    apply post h j
    intro θ' he
    rw [← h.write he]
    exact ih pw (isLowerSet_Iio _) pre θ'

/-- Compute a bare cut bill directly on a ledger. -/
theorem Stable.bill (h : o.Stable) (hs : p.FullCut s) (θ) :
    o.receipts.bill (p.tune.cut s) θ = (o.take s θ).bill := by
  rw [take_jobs]
  exact jobs_bill h (pairwise_jobs s) hs.1 (covers_jobs s hs) θ

theorem Stable.bill_bare (h : o.Stable) (θ) :
    o.receipts.bill (p.tune.cut p.bare) θ = (o.ledger θ).bill := by
  rw [h.bill p.bare_bare, take_bare]

theorem Stable.bill_univ (h : o.Stable) (hn : ¬p.rings) (θ) :
    o.receipts.bill univ θ = (o.ledger θ).bill := by
  rw [← h.bill_bare, p.bare_univ hn, Tune.cut_univ]

end Order

/-! ## Making orders from operands -/

variable {p : Plan} {σ : Type}

/-- The order at a tape and play. -/
def Riders.order (r : Riders p) (years : p.Leaf → Year) (t : Tape p) (k : Play p σ) :
    Order p where
  toRiders := r
  panel i θ := ⟨years i, i.cell, t.stage i, k.pen i θ⟩

/-- Check on the program, including lanes that aren't used:
the only clocks it may depend on are tones. -/
def Toned (k : Play p σ) : Prop :=
  ∀ i θ θ', p.Together θ θ' → k.pen i θ = k.pen i θ'

theorem Toned.stable {k : Play p σ} (h : Toned k) (r : Riders p) (years t) :
    (r.order years t k).Stable :=
  fun _ _ _ e => congrArg (Panel.mk _ _ _) (h _ _ _ e)

/-- Ledger for a screen call. -/
def Ledger.card (years : p.Leaf → Year) (c : Card p K KC) (v : Visit p) : Ledger :=
  Ledger.collection v fun i => ⟨years i, i.cell, c.stage i, c.pen i⟩

end Invoice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
