module

public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Tune

Index sets for organizing exterior wave calculations (ADS bchirp, breact).
A tune is the arrangement of packets for a single calculation. It gives
a linearly ordered set of notes (clock axes) with dimensions for their
keys (components), and a linearly ordered set of colors (used as labels
on effective edge operations). The key types can be used cast-free
across calculations via the packet interface (`Seat`).

One ordinary pen is a single packet with three notes hard, mask, tile;
its two wings have separate colors. There are other packet types too,
e.g., for modulation during a pass.

* `Voice`: shape of a packet
* `Tune`: finite ordered sequence of voices, with slots numbered
  by integers (gaps allowed)
* `Packet` and `Seat`: a position (for a seat, with voice given)
* `Note`, `key` and `Color`
* `Layout`: assemble a tune from any indexing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

structure Voice where
  notes : ℕ
  keys : Fin notes → ℕ
  colors : ℕ

abbrev Voice.key (v : Voice) (i : Fin v.notes) := Fin (v.keys i)

/-- Packet shape for the ordinary pens. -/
abbrev Voice.pen : Voice := ⟨3, fun i => if i = 0 then 23 else 1, 2⟩

structure Tune where
  slots : Finset (Voice × ℤ)
  uniq {v w i} : (v, i) ∈ slots → (w, i) ∈ slots → v = w

namespace Tune

instance : Membership (Voice × ℤ) Tune := ⟨fun t s => s ∈ t.slots⟩

theorem ext {t u : Tune} (h : ∀ v i, (v, i) ∈ t ↔ (v, i) ∈ u) : t = u := by
  have : t.slots = u.slots := Finset.ext (fun _ => h _ _)
  cases t; cases u; cases this; rfl

/-! ### Two ways of accessing packets -/

structure Packet (t : Tune) where
  voice : Voice
  id : ℤ
  mem : (voice, id) ∈ t

structure Seat (t : Tune) (v : Voice) where
  id : ℤ
  mem : (v, id) ∈ t

variable {t : Tune} {v : Voice}

abbrev Seat.packet (s : t.Seat v) : t.Packet := ⟨v, s.id, s.mem⟩

abbrev Packet.seat (p : t.Packet) : t.Seat p.voice := ⟨p.id, p.mem⟩

namespace Packet

theorem ext {p q : t.Packet} (h : p.id = q.id) : p = q := by
  obtain ⟨_, _, hp⟩ := p
  obtain ⟨_, _, hq⟩ := q
  cases h
  cases t.uniq hp hq
  rfl

instance : LinearOrder t.Packet := .lift' id (fun _ _ => ext)

theorem le_def {p q : t.Packet} : p ≤ q ↔ p.id ≤ q.id := Iff.rfl

theorem lt_def {p q : t.Packet} : p < q ↔ p.id < q.id := Iff.rfl

instance : Fintype t.Packet :=
  .ofInjective (fun p => (⟨_, p.mem⟩ : t.slots)) fun _ _ h => ext (congrArg (·.val.2) h)

end Packet

namespace Seat

theorem ext {x y : t.Seat v} (h : x.id = y.id) : x = y := by
  cases x; cases y; cases h; rfl

theorem packet_injective : Function.Injective (packet : t.Seat v → t.Packet) :=
  fun _ _ h => ext (congrArg Packet.id h)

instance : LinearOrder (t.Seat v) := .lift' id (fun _ _ => ext)

instance : Fintype (t.Seat v) := .ofInjective packet packet_injective

end Seat

/-! ### Notes and colors -/

structure Item (t : Tune) (count : Voice → ℕ) where
  packet : t.Packet
  idx : Fin (count packet.voice)

abbrev Note (t : Tune) := Item t Voice.notes
abbrev Color (t : Tune) := Item t Voice.colors
abbrev key (t : Tune) (a : t.Note) := a.packet.voice.key a.idx

variable {count : Voice → ℕ}

namespace Item

variable {a b : t.Item count}

theorem ext (hp : a.packet = b.packet) (hi : a.idx.val = b.idx.val) : a = b := by
  cases a; cases b; cases hp; cases Fin.ext hi; rfl

instance : LinearOrder (t.Item count) :=
  .lift' (fun a => toLex (a.packet.id, a.idx.val)) fun _ _ h =>
    ext (Packet.ext (congrArg (fun k => (ofLex k).1) h)) (congrArg (fun k => (ofLex k).2) h)

instance : Fintype (t.Item count) :=
  .ofSurjective
    (fun a : Σ p : t.Packet, Fin (count p.voice) => (⟨a.1, a.2⟩ : t.Item count))
    fun a => ⟨⟨a.packet, a.idx⟩, rfl⟩

theorem lt_iff :
    a < b ↔ a.packet < b.packet ∨ (a.packet = b.packet ∧ a.idx.val < b.idx.val) :=
  Prod.Lex.lt_iff.trans (or_congr Iff.rfl (and_congr ⟨Packet.ext, congrArg Packet.id⟩ Iff.rfl))

theorem lt_of_packet (h : a.packet < b.packet) : a < b := lt_iff.mpr (.inl h)

theorem packet_le (h : a ≤ b) : a.packet ≤ b.packet :=
  not_lt.mp fun k => (lt_of_packet k).not_ge h

theorem mk_mono (p : t.Packet) : StrictMono (mk (count := count) p) :=
  fun _ _ h => lt_iff.mpr (.inr ⟨rfl, h⟩)

theorem of_packet {p : t.Packet} (h : a.packet = p) : ∃ i, a = mk p i := by
  subst p
  exact ⟨_, rfl⟩

end Item

namespace Packet

abbrev note (p : t.Packet) (i : Fin p.voice.notes) : t.Note := ⟨p, i⟩

abbrev color (p : t.Packet) (i : Fin p.voice.colors) : t.Color := ⟨p, i⟩

theorem note_mono (p : t.Packet) : StrictMono p.note := Item.mk_mono p

theorem color_mono (p : t.Packet) : StrictMono p.color := Item.mk_mono p

end Packet

namespace Seat

abbrev note (s : t.Seat v) (i : Fin v.notes) : t.Note := s.packet.note i

abbrev color (s : t.Seat v) (i : Fin v.colors) : t.Color := s.packet.color i

theorem note_mono (s : t.Seat v) : StrictMono s.note := s.packet.note_mono

theorem color_mono (s : t.Seat v) : StrictMono s.color := s.packet.color_mono

end Seat

/-! ### Packet cuts -/

open Set

/-- Enlarge a packet cut to one on notes. -/
def cut (t : Tune) (s : Set t.Packet) : Set t.Note := Item.packet ⁻¹' s

theorem cut_mono : Monotone t.cut := fun _ _ h => preimage_mono h

theorem cut_lower {s : Set t.Packet} (h : IsLowerSet s) : IsLowerSet (t.cut s) :=
  fun _ _ le mem => h (Item.packet_le le) mem

theorem cut_empty : t.cut ∅ = ∅ := rfl

theorem cut_univ : t.cut univ = univ := rfl

namespace Packet

/-- Faster-side boundary of a packet, as cut on notes. -/
abbrev pre (p : t.Packet) := t.cut (Iio p)

/-- Slower-side boundary of a packet, as cut on notes. -/
abbrev post (p : t.Packet) := t.cut (Iic p)

variable (p : t.Packet)

theorem lower_pre : IsLowerSet p.pre := cut_lower (isLowerSet_Iio _)

theorem lower_post : IsLowerSet p.post := cut_lower (isLowerSet_Iic _)

theorem pre_post : p.pre ⊆ p.post := cut_mono Iio_subset_Iic_self

theorem packet_eq {a : t.Note} (h : a ∈ p.post) (g : a ∉ p.pre) : a.packet = p :=
  le_antisymm h (not_lt.mp g)

theorem pre_note (i : Fin p.voice.notes) : p.pre ⊆ Iio (p.note i) :=
  fun _ h => Item.lt_of_packet h

theorem note_post (i : Fin p.voice.notes) : Iic (p.note i) ⊆ p.post :=
  fun _ h => Item.packet_le h

theorem eq_pre_note (i : Fin p.voice.notes) (hi : i.val = 0) :
    p.pre = Iio (p.note i) := by
  refine (p.pre_note i).antisymm (fun _ h => ?_)
  rcases Item.lt_iff.mp h with h | ⟨-, h⟩
  · exact h
  · change _ < i.val at h
    rw [hi] at h
    exact absurd h (Nat.not_lt_zero _)

theorem eq_post_note (i : Fin p.voice.notes) (hi : i.val + 1 = p.voice.notes) :
    p.post = Iic (p.note i) := by
  refine Subset.antisymm ?_ (p.note_post i)
  intro a h
  change a ≤ _
  apply not_lt.mp
  intro lt
  have e := le_antisymm (show a.packet ≤ p from h) (Item.packet_le lt.le)
  obtain ⟨j, rfl⟩ : ∃ j, a = p.note j := Item.of_packet e
  have : i.val < j.val := p.note_mono.lt_iff_lt.mp lt
  omega

theorem note_succ (i j : Fin p.voice.notes) (h : i.val + 1 = j.val) :
    Iic (p.note i) = Iio (p.note j) := by
  have lt : i < j := Fin.lt_def.mpr (by omega)
  refine Subset.antisymm (fun _ ha => lt_of_le_of_lt ha (p.note_mono lt)) ?_
  intro a ha
  change a ≤ _
  apply not_lt.mp
  intro ha'
  have e := le_antisymm (show a.packet ≤ p from Item.packet_le (le_of_lt ha)) (Item.packet_le ha'.le)
  obtain ⟨k, rfl⟩ : ∃ k, a = p.note k := Item.of_packet e
  have := p.note_mono.lt_iff_lt.mp ha
  have := p.note_mono.lt_iff_lt.mp ha'
  omega

end Packet

/-! ### Pen seats -/

namespace Seat

variable (s : t.Seat .pen)

abbrev hard : t.Note := s.note 0
abbrev mask : t.Note := s.note 1
abbrev tile : t.Note := s.note 2
abbrev wing (b : Bool) : t.Color := s.color (if b then 1 else 0)

theorem hard_lt_mask : s.hard < s.mask := s.note_mono (by decide)
theorem mask_lt_tile : s.mask < s.tile := s.note_mono (by decide)
theorem hard_lt_tile : s.hard < s.tile := s.note_mono (by decide)

theorem wing_lt : s.wing false < s.wing true := s.color_mono (by decide)
theorem wing_injective : Function.Injective s.wing := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (s.wing_lt.ne h).elim
  · exact (s.wing_lt.ne' h).elim
  · rfl

theorem wing_surj {a : t.Color} (h : a.packet = s.packet) : ∃ b, a = s.wing b := by
  obtain ⟨i, rfl⟩ := Item.of_packet h
  change Fin 2 at i
  rcases show i = 0 ∨ i = 1 from by omega with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem pen_cases {a : t.Note} (h : a.packet = s.packet) :
    a = s.hard ∨ a = s.mask ∨ a = s.tile := by
  obtain ⟨i, rfl⟩ := Item.of_packet h
  change Fin 3 at i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem pre_hard : s.packet.pre = Iio s.hard := s.packet.eq_pre_note _ rfl
theorem hard_mask : Iic s.hard = Iio s.mask := s.packet.note_succ _ _ rfl
theorem mask_tile : Iic s.mask = Iio s.tile := s.packet.note_succ _ _ rfl
theorem post_tile : s.packet.post = Iic s.tile := s.packet.eq_post_note _ rfl

-- Key shapes, by definitional equality

example : t.key s.hard = Fin 23 := rfl
example : t.key s.mask = Fin 1 := rfl
example : t.key s.tile = Fin 1 := rfl

end Seat

/-! ### Layouts -/

structure Layout (α : Type) where
  voice : α → Voice
  id : α → ℤ
  inj : Function.Injective id

namespace Layout

variable {α : Type} [Finite α] (l : Layout α)

@[no_expose] def tune : Tune where
  slots := (finite_range (fun a => (l.voice a, l.id a))).toFinset
  uniq := by
    intro v w i h k
    obtain ⟨a, ha⟩ := (Set.Finite.mem_toFinset _).mp h
    obtain ⟨b, hb⟩ := (Set.Finite.mem_toFinset _).mp k
    have e := l.inj ((congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm)
    cases e
    exact congrArg Prod.fst (ha.symm.trans hb)

theorem mem_iff (v : Voice × ℤ) : v ∈ l.tune ↔ ∃ a, (l.voice a, l.id a) = v := by
  change v ∈ (finite_range (fun a => (l.voice a, l.id a))).toFinset ↔ _
  exact Set.Finite.mem_toFinset _

abbrev seat (a : α) : l.tune.Seat (l.voice a) :=
  ⟨l.id a, (l.mem_iff _).mpr ⟨a, rfl⟩⟩

abbrev packet (a : α) : l.tune.Packet := (l.seat a).packet

theorem packet_inj : Function.Injective l.packet :=
  fun _ _ h => l.inj (congrArg Packet.id h)

theorem packet_surj : Function.Surjective l.packet := by
  intro p
  obtain ⟨a, h⟩ := (l.mem_iff _).mp p.mem
  exact ⟨a, Packet.ext (congrArg Prod.snd h)⟩

def packets : α ≃ l.tune.Packet :=
  Equiv.ofBijective _ ⟨l.packet_inj, l.packet_surj⟩

/-- Define a dependent family on packets. -/
@[no_expose] def make {P : l.tune.Packet → Sort*} (f : (a : α) → P (l.packet a)) :
    (p : l.tune.Packet) → P p :=
  Equiv.piCongrLeft P l.packets f

theorem make_at {P : l.tune.Packet → Sort*} (f : (a : α) → P (l.packet a)) (a : α) :
    l.make f (l.packet a) = f a :=
  Equiv.piCongrLeft_apply_apply P l.packets f a

end Layout

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
