module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print

/-!
# Roster for a chamber

WKB batch accounting for `D.Studio`. In a chamber in a single Year we
use certain cells (`Year.Cell`), and enable some batches in these cells
for programming. A program is a spacetime field per enabled lane,
wing and sign.

A stamp for a program appearance is at the coarser resolution of
(cell, batch, sign); it can come from changing the program in any
lane of that batch, on either wing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Classical

variable [Request] [Design] [Forecast]

/-- Staffing decision. `ask` is which batches one wants to program. -/
structure Roster where
  y : Year
  cells : Finset Year.Cell
  ask : Year.Cell → Bool × Fin (Pen.Print.size y.menu) → Prop

namespace Roster

variable (r : Roster)

abbrev staff := Pen.Print.staff r.y.menu
abbrev Batch := Bool × Fin r.staff.size
abbrev Coin := Pen.Coin r.staff.size
abbrev Stamp := Year.Cell × r.Coin

/-- Actually enabled batch (the cell is present and the batch is wanted). -/
def enabled (a : Year.Cell) (b : r.Batch) : Prop :=
  a ∈ r.cells ∧ r.ask a b

theorem batch_surj : Function.Surjective r.staff.batch := by
  rintro ⟨_ | _, b⟩
  · exact ⟨_, Pen.Print.batch_lane _ b (.phys 0 (fun _ => 0))⟩
  · exact ⟨_, Pen.Print.batch_lane _ b (.solo 0)⟩

/-- One position for issuing a program. -/
@[ext]
structure Slot where
  cell : Year.Cell
  lane : r.staff.Lane
  wing : Bool
  neg : Bool
  mem : cell ∈ r.cells
  yes : r.ask cell (r.staff.batch lane)

instance : Finite r.Slot := .of_injective
  (fun s => (s.cell, s.lane, s.wing, s.neg))
  (fun _ _ h => by
    simp only [Prod.mk.injEq] at h
    exact Slot.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Slots of a cell/wing/batch (both signs). -/
def slots (a : Year.Cell) (e : Bool) (b : r.Batch) : Set r.Slot :=
  {s | s.cell = a ∧ s.wing = e ∧ r.staff.batch s.lane = b}

def flipStamp (i : r.Stamp) : r.Stamp := (i.1, i.2.flip)

/-- Wave stamps: all (present cell, wave), even if inactive. -/
def wave : Set r.Stamp :=
  {i | i.1 ∈ r.cells ∧ i.2.Wave}

def txn : Set r.Stamp :=
  {i | i ∈ r.wave ∧ i.2.batch.1 = false}

/-- Which transaction waves live in layer k or slower. -/
def rich (k : Year.Rank) : Set r.Stamp :=
  {i | i ∈ r.txn ∧ k ≤ i.1.rank}

def cost (i : r.Stamp) : ℝ :=
  if i.2.batch.1 then r.y.cheap i.1.rank else r.y.p i.1.rank

def Slot.batch {r : Roster} (s : r.Slot) : r.Batch := r.staff.batch s.lane

def Slot.flip {r : Roster} (s : r.Slot) : r.Slot := { s with neg := !s.neg }

def Slot.stamp {r : Roster} (s : r.Slot) : r.Stamp := (s.cell, .marker s.batch s.neg)

def marc : Set r.Stamp := Set.range Slot.stamp

/-- Markers for solo batches. -/
def drive : Set r.Stamp :=
  {i | i ∈ r.marc ∧ i.2.batch.1 = true}

/-- Layer lower bounds j (used), k (enabled). -/
structure Layers (j k : Year.Rank) : Prop where
  order : j ≤ k
  first {a} : a ∈ r.cells → j ≤ a.rank
  funded {a b} : r.enabled a b → k ≤ a.rank

/-! ## Ink

The actual chamber will use zoom scalars `K` and `KC`. No dependence on
offset. -/

section

variable {A C : Type} [Zero C]

/-- Read a roster array at an index (zero if unavailable). -/
def field (f : r.Slot → C) (a : Year.Cell) (l : r.staff.Lane) (e t : Bool) : C :=
  if h : r.enabled a (r.staff.batch l)
  then f ⟨a,l,e,t,h.1,h.2⟩ else 0

def ink (f : r.Slot → (Fin 4 → A) → C) (a : Year.Cell) : Pen.Ink A C :=
  fun l e t x => if h : l < r.staff.lanes then
    r.field f a ⟨l,h⟩ e t x.2 else 0

theorem ink_lane (f : r.Slot → (Fin 4 → A) → C) (a)
    (l : r.staff.Lane) (e t) :
    r.ink f a l e t = fun x => r.field f a l e t x.2 :=
  funext fun _ => dite_eq_left l.isLt

end

/-! ## Stamp facts -/

theorem flipStamp_twice : Function.Involutive r.flipStamp :=
  fun i => Prod.ext rfl i.2.flip_flip

theorem flipStamp_wave (i : r.Stamp) :
    r.flipStamp i ∈ r.wave ↔ i ∈ r.wave := by
  rcases i with ⟨_, c⟩
  cases c <;> exact Iff.rfl

theorem flipStamp_txn (i : r.Stamp) :
    r.flipStamp i ∈ r.txn ↔ i ∈ r.txn := by
  rcases i with ⟨_, c⟩
  cases c <;> exact Iff.rfl

theorem txn_wave : r.txn ⊆ r.wave := fun _ h => h.1

theorem drive_marc : r.drive ⊆ r.marc := fun _ h => h.1

theorem rich_txn (k) : r.rich k ⊆ r.txn := fun _ h => h.1

theorem cost_flipStamp (i : r.Stamp) : r.cost (r.flipStamp i) = r.cost i := by
  rcases i with ⟨_, c⟩
  cases c <;> rfl

variable {r}

theorem cost_txn {i : r.Stamp} (h : i ∈ r.txn) : r.cost i = r.y.p i.1.rank := by
  rw [cost, h.2, ite_eq_right Bool.false_ne_true]

theorem cost_solo {i : r.Stamp} (h : i ∈ r.wave \ r.txn) : r.cost i = r.y.cheap i.1.rank :=
  ite_eq_left (Bool.eq_true_of_not_eq_false fun h' => h.2 ⟨h.1,h'⟩)

namespace Slot

variable (s : r.Slot)

theorem enabled : r.enabled s.cell s.batch := ⟨s.mem,s.yes⟩

theorem in_slots : s ∈ r.slots s.cell s.wing s.batch := ⟨rfl,rfl,rfl⟩

theorem in_slots_iff (a e b) :
    s ∈ r.slots a e b ↔ s.cell = a ∧ s.wing = e ∧ s.batch = b := Iff.rfl

theorem in_marc : s.stamp ∈ r.marc := ⟨s,rfl⟩

theorem not_wave : s.stamp ∉ r.wave := by
  rw [stamp]; rcases s.batch with ⟨_ | _, _⟩ <;> exact fun h => Bool.false_ne_true h.2

theorem stamp_batch : s.stamp.2.batch = s.batch := by
  rw [stamp]; rcases s.batch with ⟨_ | _, _⟩ <;> rfl

theorem stamp_neg : s.stamp.2.neg = s.neg := by
  rw [stamp]; rcases s.batch with ⟨_ | _, _⟩ <;> rfl

theorem stamp_drive_iff : s.stamp ∈ r.drive ↔ s.batch.1 = true := by
  change (_ ∧ _) ↔ _
  rw [s.stamp_batch]
  exact and_iff_right s.in_marc

theorem stamp_eq_iff (t : r.Slot) :
    s.stamp = t.stamp ↔ s.cell = t.cell ∧ s.batch = t.batch ∧ s.neg = t.neg := by
  refine ⟨fun h => ⟨congrArg Prod.fst h, ?_, ?_⟩, ?_⟩
  · rw [← stamp_batch, ← stamp_batch t, h]
  · rw [← stamp_neg, ← stamp_neg t, h]
  · rintro ⟨a,b,c⟩
    rw [stamp, stamp, a, b, c]

theorem flip_flip : s.flip.flip = s := Slot.ext rfl rfl rfl (Bool.not_not _)

theorem flip_stamp : s.flip.stamp = r.flipStamp s.stamp := by
  change (s.cell, Pen.Coin.marker s.batch (!s.neg)) =
    (s.cell, (Pen.Coin.marker s.batch s.neg).flip)
  rcases s.batch with ⟨_ | _, _⟩ <;> rfl

theorem flip_slots (a e b) : s.flip ∈ r.slots a e b ↔ s ∈ r.slots a e b := Iff.rfl

end Slot

theorem slots_nonempty {a e b} : (r.slots a e b).Nonempty ↔ r.enabled a b := by
  constructor
  · rintro ⟨s, rfl, rfl, rfl⟩
    exact s.enabled
  · rintro ⟨h₁,h₂⟩
    obtain ⟨l,rfl⟩ := r.batch_surj b
    exact ⟨⟨a,l,e,false,h₁,h₂⟩,rfl,rfl,rfl⟩

theorem marker_marc_iff {a b t} :
    (a, Pen.Coin.marker b t) ∈ r.marc ↔ r.enabled a b := by
  constructor
  · rintro ⟨s, hs⟩
    have e : s.cell = a := congrArg Prod.fst hs
    subst a
    have e : s.batch = b := by
      rw [← s.stamp_batch, hs]
      rcases b with ⟨_ | _, _⟩ <;> rfl
    subst b
    exact s.enabled
  · rintro ⟨h₁,h₂⟩
    obtain ⟨l,rfl⟩ := r.batch_surj b
    exact ⟨⟨a,l,false,t,h₁,h₂⟩,rfl⟩

theorem no_slots_iff : IsEmpty r.Slot ↔ ∀ a b, ¬ r.enabled a b :=
  ⟨fun _ _ _ h =>
     let ⟨s,_⟩ := (slots_nonempty (e := false)).mpr h
     isEmptyElim s,
    fun h => ⟨fun s => h _ _ s.enabled⟩⟩

theorem drive_empty (h : ∀ a b, r.enabled a b → b.1 = false) : r.drive = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (by
    intro i hi
    obtain ⟨s,rfl⟩ := hi.1
    exact Bool.false_ne_true ((h _ _ s.enabled).symm.trans (s.stamp_drive_iff.mp hi)))

theorem rich_all {k} (h : ∀ a ∈ r.cells, k ≤ a.rank) : r.rich k = r.txn :=
  (r.rich_txn k).antisymm fun _ hi => ⟨hi,h _ hi.1.1⟩

section

variable {A C : Type} [Zero C]

theorem field_slot (f : r.Slot → C) (s : r.Slot) :
    r.field f s.cell s.lane s.wing s.neg = f s := dite_eq_left s.enabled

theorem field_off (f : r.Slot → C) {a l} (h : ¬ r.enabled a (r.staff.batch l)) (e t) :
    r.field f a l e t = 0 := dite_eq_right h

theorem ink_slot (f : r.Slot → (Fin 4 → A) → C) (s : r.Slot) :
    r.ink f s.cell s.lane s.wing s.neg = fun x => f s x.2 := by
  rw [ink_lane, field_slot]

theorem ink_off (f : r.Slot → (Fin 4 → A) → C) {a} {l : r.staff.Lane}
    (h : ¬ r.enabled a (r.staff.batch l)) (e t) :
    r.ink f a l e t = 0 := by
  rw [ink_lane, field_off _ h]
  rfl

variable (r)

theorem field_zero (a l e t) : (r.field 0 a l e t : C) = 0 := by unfold field; split <;> rfl

theorem ink_out (f : r.Slot → (Fin 4 → A) → C) {l : ℕ} (h : ¬l < r.staff.lanes) (a e t) :
    r.ink f a l e t = 0 :=
  funext fun _ => dite_eq_right h

theorem ink_zero (a) : (r.ink 0 a : Pen.Ink A C) = 0 := by
  funext l e t x
  unfold ink
  split
  · rw [field_zero]
    rfl
  · rfl

end

end Roster

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
