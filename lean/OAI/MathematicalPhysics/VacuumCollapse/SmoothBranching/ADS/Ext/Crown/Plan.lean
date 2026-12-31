module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTune

/-!
# Crown: packet arrangements in staged solves

The application uses a particular shape of `Tune` (a `Plan`) for compact stages,
with the following packets from fastest to slowest:

* Pens ("leaves") from the upcoming year
* Optionally, a single-note guest between the two stands
* Pens from this year
* Optionally, an extra packet of slow modulations (tones), without colors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

inductive Stand
  | ahead
  | now

namespace Stand

def index : Stand → Fin 2
  | ahead => 0
  | now => 1

theorem index_inj : Function.Injective index := by
  intro i j
  cases i <;> cases j <;> simp [index]

instance : LinearOrder Stand := .lift' index index_inj

instance : Fintype Stand := .ofInjective _ index_inj

theorem lt_iff {i j : Stand} : i < j ↔ i = ahead ∧ j = now := by
  cases i <;> cases j <;> decide

end Stand

structure Cameo where
  keys : ℕ
  colors : ℕ

instance : Inhabited Cameo := ⟨⟨0, 0⟩⟩

abbrev Cameo.voice (g : Cameo) : Voice := ⟨1, fun _ => g.keys, g.colors⟩

structure Tail where
  notes : ℕ
  keys : Fin notes → ℕ

instance : Inhabited Tail := ⟨⟨0, Fin.elim0⟩⟩

abbrev Tail.voice (t : Tail) : Voice := ⟨t.notes, t.keys, 0⟩

variable [Request] [Design]

structure Plan where
  ahead : Finset Year.Cell
  guest : Option Cameo
  now : Finset Year.Cell
  tail : Option Tail

namespace Plan

variable (p : Plan)

abbrev visits : Prop := p.guest.isSome
abbrev rings : Prop := p.tail.isSome

abbrev cameo : Cameo := p.guest.getD default
abbrev tone : Tail := p.tail.getD default

theorem visits_of_color (i : Fin p.cameo.colors) : p.visits := by
  rw [cameo] at i
  cases h : p.guest
  · rw [h] at i
    exact Fin.elim0 i
  · rw [visits, h]; rfl

abbrev cells : Stand → Finset Year.Cell
  | .ahead => p.ahead
  | .now => p.now

abbrev occupied (s : Stand) : Prop := (p.cells s).Nonempty

structure Leaf where
  stand : Stand
  cell : Year.Cell
  mem : cell ∈ p.cells stand

/-! ### Slot numbers -/

abbrev n : ℕ := 32 * c 50

def number : Stand → Year.Cell → ℕ
  | .ahead, a => a.index
  | .now, a => n + 1 + a.index

namespace Leaf

variable {p}

theorem ext {i j : p.Leaf} (hs : i.stand = j.stand) (hc : i.cell = j.cell) : i = j := by
  cases i; cases j; cases hs; cases hc; rfl

instance : Fintype p.Leaf := .ofInjective (fun i => (i.stand, i.cell))
  fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem occupied (i : p.Leaf) : p.occupied i.stand := ⟨i.cell, i.mem⟩

abbrev index (i : p.Leaf) : ℕ := number i.stand i.cell

theorem index_lt (i : p.Leaf) : i.index < n + 1 + n := by
  have h : i.cell.index < n := i.cell.index_lt
  unfold index
  cases i.stand <;> rw [number] <;> omega

theorem index_ahead {i : p.Leaf} (h : i.stand = .ahead) : i.index < n := by
  rw [index, h, number]
  exact i.cell.index_lt

theorem index_now {i : p.Leaf} (h : i.stand = .now) : n < i.index := by
  rw [index, h, number]; omega

theorem index_ne (i : p.Leaf) : i.index ≠ n := by
  cases h : i.stand
  · exact (index_ahead h).ne
  · exact (index_now h).ne'

variable {i j : p.Leaf}

theorem index_lt_of_stand (h : i.stand < j.stand) : i.index < j.index :=
  (index_ahead (Stand.lt_iff.mp h).1).trans (index_now (Stand.lt_iff.mp h).2)

theorem stand_le_index (h : i.index ≤ j.index) : i.stand ≤ j.stand :=
  not_lt.mp fun h' => (index_lt_of_stand h').not_ge h

theorem index_inj : Function.Injective (index : p.Leaf → ℕ) := by
  intro i j h
  have hs := le_antisymm (stand_le_index h.le) (stand_le_index h.ge)
  refine ext hs (Year.Cell.index_inj ?_)
  rw [index, index, hs] at h
  revert h
  cases j.stand
  · exact id
  · exact Nat.add_left_cancel

instance : LinearOrder p.Leaf := .lift' index index_inj

theorem stand_le (h : i ≤ j) : i.stand ≤ j.stand := stand_le_index h

theorem lt_of_stand (h : i.stand < j.stand) : i < j := index_lt_of_stand h

theorem lt_iff_cell (h : i.stand = j.stand) : i < j ↔ i.cell < j.cell := by
  change i.index < j.index ↔ _
  rw [index, index, h]
  cases j.stand
  · rfl
  · rw [number, number, Nat.add_lt_add_iff_left]; rfl

end Leaf

inductive Slot where
  | pen (i : p.Leaf)
  | guest (h : p.visits)
  | tone (h : p.rings)

namespace Slot

variable {p}

def index : p.Slot → ℕ
  | .pen i => i.index
  | .guest _ => n
  | .tone _ => n + 1 + n

theorem index_le : ∀ a : p.Slot, a.index ≤ n + 1 + n
  | pen i => i.index_lt.le
  | guest _ => Nat.le_add_left ..
  | tone _ => le_refl _

theorem index_inj : Function.Injective (index : p.Slot → ℕ) := by
  have h : n < n + 1 + n := by omega
  rintro (i|_|_) (j|_|_) e
  · exact congrArg pen (Leaf.index_inj e)
  · exact (i.index_ne e).elim
  · exact (i.index_lt.ne e).elim
  · exact (j.index_ne e.symm).elim
  · rfl
  · exact (h.ne e).elim
  · exact (j.index_lt.ne' e).elim
  · exact (h.ne' e).elim
  · rfl

instance : Finite p.Slot := Finite.of_injective
  (fun a => (⟨_, Nat.lt_succ_of_le a.index_le⟩ : Fin _))
  (fun _ _ h => index_inj (congrArg Fin.val h))

def voice : p.Slot → Voice
  | .pen _ => .pen
  | .guest _ => p.cameo.voice
  | .tone _ => p.tone.voice

end Slot

def layout : Tune.Layout p.Slot where
  voice := Slot.voice
  id a := a.index
  inj := fun _ _ h => Slot.index_inj (Int.ofNat_inj.mp h)

/-! ### The tune -/

def tune : Tune := p.layout.tune

abbrev Leaf.seat {p : Plan} (i : p.Leaf) : p.tune.Seat .pen :=
  ⟨i.index, (p.layout.seat (.pen i)).mem⟩

abbrev guestSeat (h : p.visits) : p.tune.Seat p.cameo.voice :=
  ⟨n, (p.layout.seat (.guest h)).mem⟩

abbrev toneSeat (h : p.rings) : p.tune.Seat p.tone.voice :=
  ⟨(↑(n + 1 + n) : ℤ), (p.layout.seat (.tone h)).mem⟩

abbrev guestNote (h : p.visits) : p.tune.Note := (p.guestSeat h).note (0 : Fin 1)

abbrev toneNote (h : p.rings) (i : Fin p.tone.notes) : p.tune.Note :=
  (p.toneSeat h).note i

abbrev guestColor (i : Fin p.cameo.colors) : p.tune.Color :=
  (p.guestSeat (p.visits_of_color i)).color i

theorem guestColor_inj : Function.Injective p.guestColor := by
  intro i j h
  exact (p.guestSeat (p.visits_of_color i)).color_mono.injective h

variable {p}

theorem Leaf.packet_mono : StrictMono (fun i : p.Leaf => i.seat.packet) :=
  fun _ _ h => Int.ofNat_lt.mpr h

theorem Leaf.seat_mono : StrictMono (Leaf.seat : p.Leaf → _) := Leaf.packet_mono

theorem Leaf.lt_guest {i : p.Leaf} (h : p.visits) (hi : i.stand = .ahead) :
    i.seat.packet < (p.guestSeat h).packet :=
  Int.ofNat_lt.mpr (Leaf.index_ahead hi)

theorem Leaf.guest_lt {i : p.Leaf} (h : p.visits) (hi : i.stand = .now) :
    (p.guestSeat h).packet < i.seat.packet :=
  Int.ofNat_lt.mpr (Leaf.index_now hi)

theorem Leaf.ne_guest (i : p.Leaf) (h : p.visits) :
    i.seat.packet ≠ (p.guestSeat h).packet := by
  cases hi : i.stand
  · exact (i.lt_guest h hi).ne
  · exact (i.guest_lt h hi).ne'

theorem Leaf.lt_guest_iff {i : p.Leaf} {h : p.visits} :
    i.seat.packet < (p.guestSeat h).packet ↔ i.stand = .ahead := by
  refine ⟨fun g => ?_, i.lt_guest h⟩
  cases hi : i.stand
  · rfl
  · exact (g.not_gt (i.guest_lt h hi)).elim

theorem Leaf.guest_lt_iff {i : p.Leaf} {h : p.visits} :
    (p.guestSeat h).packet < i.seat.packet ↔ i.stand = .now := by
  refine ⟨fun g => ?_, i.guest_lt h⟩
  cases hi : i.stand
  · exact (g.not_gt (i.lt_guest h hi)).elim
  · rfl

theorem Leaf.lt_tone (i : p.Leaf) (h : p.rings) :
    i.seat.packet < (p.toneSeat h).packet :=
  Int.ofNat_lt.mpr i.index_lt

theorem guest_lt_tone (h : p.visits) (k : p.rings) :
    (p.guestSeat h).packet < (p.toneSeat k).packet :=
  Int.ofNat_lt.mpr (by omega : n < n + 1 + n)

/-! ### Defining families on packets, notes and colors -/

universe u
variable (p)

section
variable (motive : p.tune.Packet → Sort u)
variable (pen : ∀ i : p.Leaf, motive i.seat.packet)
variable (guest : ∀ h, motive (p.guestSeat h).packet)
variable (tone : ∀ h, motive (p.toneSeat h).packet)

@[no_expose] def packetCases : ∀ a, motive a :=
  p.layout.make (P := motive)
    (Slot.rec (motive := fun s => motive (p.layout.packet s)) pen guest tone)

@[simp] theorem packetCases_pen (i : p.Leaf) :
    p.packetCases motive pen guest tone i.seat.packet = pen i := by
  unfold packetCases
  exact p.layout.make_at (P := motive) _ (.pen i)

@[simp] theorem packetCases_guest (h : p.visits) :
    p.packetCases motive pen guest tone (p.guestSeat h).packet = guest h := by
  unfold packetCases
  exact p.layout.make_at (P := motive) _ (.guest h)

@[simp] theorem packetCases_tone (h : p.rings) :
    p.packetCases motive pen guest tone (p.toneSeat h).packet = tone h := by
  unfold packetCases
  exact p.layout.make_at (P := motive) _ (.tone h)

end

theorem le_tone (h : p.rings) (a : p.tune.Packet) : a ≤ (p.toneSeat h).packet := by
  cases a using p.packetCases with
  | pen i => exact (i.lt_tone h).le
  | guest v => exact (guest_lt_tone v h).le
  | tone => exact le_refl _

theorem post_tone (h : p.rings) : (p.toneSeat h).packet.post = Set.univ :=
  Set.eq_univ_of_forall fun _ => p.le_tone h _

section
variable (motive : p.tune.Note → Sort u)
variable (pen : ∀ (i : p.Leaf) (j : Fin 3), motive (i.seat.note j))
variable (guest : ∀ h, motive (p.guestNote h))
variable (tone : ∀ h j, motive (p.toneNote h j))

@[no_expose] def noteCases (a : p.tune.Note) : motive a :=
  p.packetCases (fun b => ∀ j, motive (b.note j))
    pen (fun h (j : Fin 1) => (Subsingleton.elim (0 : Fin 1) j) ▸ guest h) tone a.packet a.idx

@[simp] theorem noteCases_pen (i : p.Leaf) (j : Fin 3) :
    p.noteCases motive pen guest tone (i.seat.note j) = pen i j := by
  unfold noteCases
  exact congrFun (p.packetCases_pen _ _ _ _ i) j

@[simp] theorem noteCases_guest (h : p.visits) :
    p.noteCases motive pen guest tone (p.guestNote h) = guest h := by
  unfold noteCases
  exact congrFun (p.packetCases_guest (fun b => ∀ j, motive (b.note j)) _ _ _ h) (0 : Fin 1)

@[simp] theorem noteCases_tone (h : p.rings) (j : Fin p.tone.notes) :
    p.noteCases motive pen guest tone (p.toneNote h j) = tone h j := by
  unfold noteCases
  exact congrFun (p.packetCases_tone _ _ _ _ h) j

end

section
variable (motive : p.tune.Color → Sort u)
variable (pen : ∀ (i : p.Leaf) (b : Bool), motive (i.seat.wing b))
variable (guest : ∀ j, motive (p.guestColor j))

private def splitPen (i : p.Leaf) (j : Fin 2) : motive (i.seat.color j) :=
  if hj : j = 0 then hj.symm ▸ pen i false
  else (show 1 = j from by omega) ▸ pen i true

@[no_expose] def colorCases (a : p.tune.Color) : motive a :=
  p.packetCases (fun b => ∀ j, motive (b.color j))
    (splitPen p motive pen) (fun _ => guest) (fun _ i => Fin.elim0 i) a.packet a.idx

@[simp] theorem colorCases_pen (i : p.Leaf) (b : Bool) :
    p.colorCases motive pen guest (i.seat.wing b) = pen i b := by
  unfold colorCases
  calc
    _ = splitPen p motive pen i (if b then 1 else 0) :=
      congrFun (p.packetCases_pen _ _ _ _ i) (if b then (1 : Fin 2) else 0)
    _ = _ := by cases b <;> rfl

@[simp] theorem colorCases_guest (j : Fin p.cameo.colors) :
    p.colorCases motive pen guest (p.guestColor j) = guest j := by
  unfold colorCases
  exact congrFun (p.packetCases_guest (fun b => ∀ k, motive (b.color k)) _ _ _ (p.visits_of_color j)) j

end

theorem card_leaf : Fintype.card p.Leaf ≤ n+1+n := by
  rw [← Fintype.card_fin (n+1+n)]
  exact Fintype.card_le_of_injective (fun i => ⟨_, i.index_lt⟩)
    (fun _ _ h => Leaf.index_inj (congrArg Fin.val h))

theorem card_color : Fintype.card p.tune.Color ≤ Fintype.card p.Leaf * 2 + p.cameo.colors := by
  let f : p.Leaf × Bool ⊕ Fin p.cameo.colors → p.tune.Color :=
    Sum.elim (fun x => x.1.seat.wing x.2) p.guestColor
  have hf : Function.Surjective f := by
    intro a
    cases a using p.colorCases with
    | pen i b => exact ⟨.inl (i,b), rfl⟩
    | guest j => exact ⟨.inr j, rfl⟩
  simpa using Fintype.card_le_of_surjective f hf

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
