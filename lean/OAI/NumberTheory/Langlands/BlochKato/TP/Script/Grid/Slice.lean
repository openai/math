module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Slices

The lattice of bounded subobjects in the directed union
of a grid, represented by their actual sets of elements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]

variable (g : Grid C P) {p q : P}

def IsSlice (S : Set g.Space) : Prop :=
  ∃ (p : P) (s : Sb (g.obj p)), ∀ x, x ∈ S ↔ ∃ y ∈ s, g.incl p y = x

structure Slice where
  carrier : Set g.Space
  isSlice : g.IsSlice carrier

instance : SetLike g.Slice g.Space where
  coe := Slice.carrier
  coe_injective S T h := by cases S; cases T; cases h; rfl

instance : PartialOrder g.Slice := .ofSetLike _ _

@[ext] lemma Slice.ext {g : Grid C P} {S T : g.Slice} (h : ∀ x, x ∈ S ↔ x ∈ T) :
    S = T := SetLike.ext h

def send (s : Sb (g.obj p)) : g.Slice :=
  ⟨{x | ∃ y ∈ s, g.incl p y = x}, p, s, fun _ => .rfl⟩

lemma mem_send {s : Sb (g.obj p)} {x} : x ∈ g.send s ↔ ∃ y ∈ s, g.incl p y = x :=
  .rfl

@[simp] lemma incl_mem_send {s : Sb (g.obj p)} {y} :
    g.incl p y ∈ g.send s ↔ y ∈ s := by
  simp only [mem_send, (g.incl_injective p).eq_iff, exists_eq_right]

@[simp] lemma send_le_send {s t : Sb (g.obj p)} : g.send s ≤ g.send t ↔ s ≤ t := by
  constructor
  · intro h y hy
    exact g.incl_mem_send.mp (h (g.incl_mem_send.mpr hy))
  · rintro h _ ⟨y, hy, rfl⟩
    exact ⟨y, h hy, rfl⟩

lemma send_injective : Function.Injective (g.send (p := p)) :=
  fun _ _ h => le_antisymm (g.send_le_send.mp h.le) (g.send_le_send.mp h.ge)

@[simp] lemma send_push_inc (h : p ≤ q) (s : Sb (g.obj p)) :
    g.send ((g.inc h).push s) = g.send s := by
  ext
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (g.incl_inc h y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, g.incl_inc h y⟩

namespace Slice

variable {g}

lemma exists_send (S : g.Slice) : ∃ p s, g.send (p := p) s = S := by
  obtain ⟨p, s, h⟩ := S.isSlice
  exact ⟨p, s, Slice.ext fun x => (h x).symm⟩

lemma exists_send_pair (S T : g.Slice) :
    ∃ (p : P) (s t : Sb (g.obj p)), g.send s = S ∧ g.send t = T := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  obtain ⟨q, t, rfl⟩ := T.exists_send
  exact ⟨p ⊔ q, _, _, g.send_push_inc le_sup_left s, g.send_push_inc le_sup_right t⟩

@[simp] lemma zero_mem (S : g.Slice) : (0 : g.Space) ∈ S := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  exact ⟨0, s.zero_mem, map_zero _⟩

lemma add_mem (S : g.Slice) {x y} : x ∈ S → y ∈ S → x + y ∈ S := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact ⟨_, s.add_mem hx hy, map_add ..⟩

lemma neg_mem (S : g.Slice) {x} : x ∈ S → -x ∈ S := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  rintro ⟨x, hx, rfl⟩
  exact ⟨_, s.neg_mem hx, map_neg ..⟩

def sub (S : g.Slice) : AddSubgroup g.Space where
  carrier := S
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  neg_mem' := S.neg_mem

@[simp] lemma mem_sub {S : g.Slice} {x} : x ∈ S.sub ↔ x ∈ S := .rfl

lemma sub_mem (S : g.Slice) {x y} : x ∈ S → y ∈ S → x - y ∈ S :=
  S.sub.sub_mem

end Slice

private lemma send_mem_inf (s t : Sb (g.obj p)) (x) :
    x ∈ g.send (s ⊓ t) ↔ x ∈ g.send s ∧ x ∈ g.send t := by
  refine ⟨fun h => ⟨g.send_le_send.mpr inf_le_left h, g.send_le_send.mpr inf_le_right h⟩, ?_⟩
  rintro ⟨⟨y, hy, rfl⟩, h⟩
  exact ⟨y, ⟨hy, g.incl_mem_send.mp h⟩, rfl⟩

private lemma send_mem_sup (s t : Sb (g.obj p)) (x) :
    x ∈ g.send (s ⊔ t) ↔ ∃ y ∈ g.send s, ∃ z ∈ g.send t, y + z = x := by
  constructor
  · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, (map_add ..).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, z, hz, rfl⟩, map_add ..⟩

private lemma send_mem_bot (p : P) (x) :
    x ∈ g.send (⊥ : Sb (g.obj p)) ↔ x = 0 := by simp [mem_send, eq_comm]

instance : Lattice g.Slice where
  inf S T := ⟨{x | x ∈ S ∧ x ∈ T}, by
    obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
    exact ⟨p, s ⊓ t, fun x => (g.send_mem_inf s t x).symm⟩⟩
  sup S T := ⟨{x | ∃ y ∈ S, ∃ z ∈ T, y + z = x}, by
    obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
    exact ⟨p, s ⊔ t, fun x => (g.send_mem_sup s t x).symm⟩⟩
  le_sup_left _ T := fun x h => ⟨x, h, 0, T.zero_mem, add_zero _⟩
  le_sup_right S _ := fun x h => ⟨0, S.zero_mem, x, h, zero_add _⟩
  sup_le _ _ U h k := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact U.add_mem (h hx) (k hy)
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h k := fun _ a => ⟨h a, k a⟩

instance : OrderBot g.Slice where
  bot := ⟨{x | x = 0}, by
    obtain ⟨p⟩ := ‹Nonempty P›
    exact ⟨p, ⊥, fun x => (g.send_mem_bot p x).symm⟩⟩
  bot_le S := by
    intro x h
    change x = 0 at h
    exact h.symm ▸ S.zero_mem

lemma send_inf (s t : Sb (g.obj p)) : g.send (s ⊓ t) = g.send s ⊓ g.send t :=
  Slice.ext (g.send_mem_inf s t)

lemma send_sup (s t : Sb (g.obj p)) : g.send (s ⊔ t) = g.send s ⊔ g.send t :=
  Slice.ext (g.send_mem_sup s t)

@[simp] lemma send_bot (p : P) : g.send (⊥ : Sb (g.obj p)) = ⊥ :=
  Slice.ext (g.send_mem_bot p)

namespace Slice

variable {g}

@[simp] lemma mem_inf {S T : g.Slice} {x} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := .rfl

lemma mem_sup {S T : g.Slice} {x} :
    x ∈ S ⊔ T ↔ ∃ y ∈ S, ∃ z ∈ T, y + z = x := .rfl

@[simp] lemma mem_bot {x} : x ∈ (⊥ : g.Slice) ↔ x = 0 := .rfl

end Slice

def piece (p : P) : g.Slice :=
  ⟨g.wire p, p, ⊤, fun x => by
    change (∃ y, g.incl p y = x) ↔ _
    simp⟩

lemma mem_piece {x} : x ∈ g.piece p ↔ x ∈ g.wire p := .rfl

@[simp] lemma send_top (p : P) : g.send (⊤ : Sb (g.obj p)) = g.piece p := by
  ext x
  change _ ↔ ∃ y, g.incl p y = x
  simp [mem_send]

lemma send_le_piece (s : Sb (g.obj p)) : g.send s ≤ g.piece p :=
  g.send_top p ▸ g.send_le_send.mpr le_top

lemma piece_mono : Monotone g.piece := g.wire_mono

namespace Slice

variable {g}

lemma exists_piece (S : g.Slice) : ∃ p, S ≤ g.piece p := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  exact ⟨p, g.send_le_piece s⟩

lemma isSb (S : g.Slice) (p : P) : IsSb fun y => g.incl p y ∈ S := by
  obtain ⟨q, s, rfl⟩ := S.exists_send
  let a : p ≤ p ⊔ q := le_sup_left
  let b : q ≤ p ⊔ q := le_sup_right
  rw [← g.send_push_inc b s]
  refine ((g.inc a).pull ((g.inc b).push s)).isSb.congr fun y => ?_
  rw [← g.incl_inc a y, g.incl_mem_send]
  rfl

/-- Restriction of a slice to any one wire. -/
def atWire (S : g.Slice) (p : P) : Sb (g.obj p) := ⟨_, S.isSb p⟩

lemma mem_atWire {S : g.Slice} {y} : y ∈ S.atWire p ↔ g.incl p y ∈ S := .rfl

lemma send_atWire (S : g.Slice) (p : P) :
    g.send (S.atWire p) = S ⊓ g.piece p := by
  ext x
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨h, y, rfl⟩
  · rintro ⟨h, y, rfl⟩
    exact ⟨y, h, rfl⟩

lemma send_atWire_of {S : g.Slice} (h : S ≤ g.piece p) :
    g.send (S.atWire p) = S :=
  (S.send_atWire p).trans (inf_eq_left.mpr h)

end Slice

@[simp] lemma atWire_send (s : Sb (g.obj p)) : (g.send s).atWire p = s :=
  Sb.ext fun _ => g.incl_mem_send

variable [Measured C]

def Slice.rank {g : Grid C P} (S : g.Slice) : ℝ :=
  (len C).sb (S.atWire S.exists_piece.choose)

@[simp] lemma rank_send (s : Sb (g.obj p)) : (g.send s).rank = (len C).sb s := by
  suffices ∀ q, g.send s ≤ g.piece q →
      (len C).sb ((g.send s).atWire q) = (len C).sb s from
    this _ (g.send s).exists_piece.choose_spec
  intro q hq
  let a : p ≤ p ⊔ q := le_sup_left
  let b : q ≤ p ⊔ q := le_sup_right
  rw [← (len C).sb_push_monic (g.monic b), ← (len C).sb_push_monic (g.monic a) s]
  congr 1
  apply g.send_injective
  rw [send_push_inc, send_push_inc, Slice.send_atWire_of hq]

@[simp] lemma rank_piece (p : P) : (g.piece p).rank = len C (g.obj p) := by
  rw [← g.send_top, rank_send, Length.sb_top]

namespace Slice

@[simp] lemma rank_bot : (⊥ : g.Slice).rank = 0 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rw [← g.send_bot p, rank_send, Length.sb_bot]

lemma rank_strictMono : StrictMono (rank (g := g)) := by
  intro S T
  obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
  rw [lt_iff_le_not_ge, send_le_send, send_le_send, ← lt_iff_le_not_ge, rank_send, rank_send]
  exact fun h => (len_faithful C).sb_strictMono _ h

variable {g}

lemma rank_mono {S T : g.Slice} (h : S ≤ T) : S.rank ≤ T.rank :=
  (rank_strictMono g).monotone h

lemma rank_nonneg (S : g.Slice) : 0 ≤ S.rank :=
  (rank_bot g).symm.le.trans (rank_mono bot_le)

lemma eq_of_rank_le {S T : g.Slice} (h : S ≤ T) (hr : T.rank ≤ S.rank) : S = T :=
  h.eq_or_lt.resolve_right fun lt => (rank_strictMono g lt).not_ge hr

lemma modular (S T : g.Slice) :
    (S ⊔ T).rank + (S ⊓ T).rank = S.rank + T.rank := by
  obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
  rw [← send_sup, ← send_inf]
  simp only [rank_send]
  exact (len C).modular s t

end Slice
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
