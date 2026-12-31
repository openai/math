module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Frame
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Untyped arrays

Collect all finite-array predicates in a single lattice. A `Cut` is
concretely a set of points. Upon choosing a finite coordinate frame
covering its support it amounts to a typed `PP` predicate. This file
sets up changing frame and the lattice operations; relation calculus
follows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- A predicate in the untyped array. -/
structure Cut (S : PP Mat) where
  carrier : Set (Pt S)
  presented : ∃ (a : Mat) (e : Frame a) (p : S.pred a),
    ∀ x, x ∈ carrier ↔ ∃ y, S.model.mem p y ∧ e.pack y = x

namespace Cut

variable {S : PP Mat} {a b : Mat} {X Y : Cut S}

instance : SetLike (Cut S) (Pt S) where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

instance : PartialOrder (Cut S) := .ofSetLike (Cut S) (Pt S)

theorem le_def : X ≤ Y ↔ ∀ ⦃x⦄, x ∈ X → x ∈ Y := Iff.rfl

@[ext] theorem ext (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := SetLike.ext h

/-- Only use coordinates in the given block. -/
def In (X : Cut S) (s : Set Key) : Prop :=
  ∀ ⦃x⦄, x ∈ X → x.In s

theorem In.mono {s t : Set Key} (h : X.In s) (hst : s ⊆ t) : X.In t :=
  fun _ hx => (h hx).mono hst

theorem In.of_le {s} (h : Y.In s) (h' : X ≤ Y) : X.In s :=
  fun _ hx => h (h' hx)

/-- Place a typed predicate on a coordinate block. -/
def place (e : Frame a) (p : S.pred a) : Cut S where
  carrier := {x | ∃ y, S.model.mem p y ∧ e.pack y = x}
  presented := ⟨a, e, p, fun _ => Iff.rfl⟩

theorem exists_place (X : Cut S) : ∃ (a : Mat) (e : Frame a), ∃ p, X = place e p := by
  obtain ⟨a, e, p, h⟩ := X.presented
  exact ⟨a, e, p, ext h⟩

theorem mem_place {e : Frame a} {p : S.pred a} {x : Pt S} :
    x ∈ place e p ↔ ∃ y, S.model.mem p y ∧ e.pack y = x := Iff.rfl

@[simp] theorem pack_mem_place {e : Frame a} {p : S.pred a} {x} :
    e.pack x ∈ place e p ↔ S.model.mem p x := by
  simp [mem_place]

@[simp] theorem place_le_place {e : Frame a} {p q : S.pred a} :
    place e p ≤ place e q ↔ p ≤ q := by
  rw [S.le_iff]
  constructor
  · intro h x hx
    rw [← pack_mem_place (e := e)] at *
    exact h hx
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨x, h _ hx, rfl⟩

@[simp] theorem place_inj {e : Frame a} {p q : S.pred a} :
    place e p = place e q ↔ p = q := by
  rw [le_antisymm_iff, place_le_place, place_le_place, le_antisymm_iff]

theorem place_in (e : Frame a) (p : S.pred a) : (place e p).In e.range := by
  rintro _ ⟨x, _, rfl⟩
  exact e.pack_in x

@[simp] theorem mem_place_top {e : Frame a} {x : Pt S} :
    x ∈ place e ⊤ ↔ x.In e.range :=
  ⟨fun h => place_in _ _ h, fun h => ⟨_, S.model.mem_top _, Frame.pack_read h⟩⟩

theorem le_place_top {e : Frame a} : X ≤ place e ⊤ ↔ X.In e.range :=
  ⟨fun h => (place_in _ _).of_le h, fun h _ hx => mem_place_top.mpr (h hx)⟩

/-- The finite-coordinate shadow by reading frame coordinates. -/
theorem exists_shadow (X : Cut S) (f : Frame b) :
    ∃ q : S.pred b, ∀ y, S.model.mem q y ↔ ∃ x ∈ X, f.read x = y := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  exact ⟨S.map (e.change f) p, fun y => by
    simp [mem_place, S.model.mem_map, Frame.act_change]⟩

/-- Read out coordinates in a frame. -/
def shadow (f : Frame b) (X : Cut S) : S.pred b :=
  (exists_shadow X f).choose

theorem mem_shadow {f : Frame b} {y} :
    S.model.mem (shadow f X) y ↔ ∃ x ∈ X, f.read x = y :=
  (exists_shadow X f).choose_spec y

theorem shadow_place_change (f : Frame b) (e : Frame a) (p : S.pred a) :
    shadow f (place e p) = S.map (e.change f) p := by
  rw [S.eq_iff]
  simp [mem_shadow, mem_place, S.model.mem_map, Frame.act_change]

@[simp] theorem shadow_place (e : Frame a) (p : S.pred a) :
    shadow e (place e p) = p := by
  rw [S.eq_iff]
  simp [mem_shadow, mem_place]

theorem place_shadow {e : Frame a} (h : X.In e.range) :
    place e (shadow e X) = X := by
  ext x
  rw [mem_place]
  simp only [mem_shadow]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [Frame.pack_read (h hy)]
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, Frame.pack_read (h hx)⟩

theorem place_change {e : Frame a} {f : Frame b} {p : S.pred a}
    (h : (place e p).In f.range) :
    place f (S.map (e.change f) p) = place e p := by
  rw [← shadow_place_change, place_shadow h]

theorem place_expand {e : Frame a} {f : Frame b} (h : e.range ⊆ f.range)
    (p : S.pred a) :
    place f (S.map (e.change f) p) = place e p :=
  place_change ((place_in e p).mono h)

theorem In.exists_place {e : Frame a} (h : X.In e.range) : ∃ p, X = place e p :=
  ⟨_, (place_shadow h).symm⟩

/-- Whole cut on a coordinate block. -/
def axis (K : Finset Key) : Cut S := place (Frame.keys K) ⊤

@[simp] theorem mem_axis {K : Finset Key} {x : Pt S} :
    x ∈ axis K ↔ x.In K := by simp [axis]

theorem le_axis {K : Finset Key} : X ≤ axis K ↔ X.In K := by
  rw [axis, le_place_top, Frame.range_keys]

/-- Whole one-coordinate axis at the zero key. -/
def unit : Cut S := place (Frame.single 0) ⊤

theorem finite_keys (X : Cut S) : {k | ∃ x ∈ X, x k ≠ 0}.Finite := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  apply e.finite_range.subset
  rintro k ⟨_, hx, h⟩
  exact of_not_not fun hk => h (place_in _ _ hx k hk)

/-- Minimal coordinate support. -/
def keys (X : Cut S) : Finset Key := X.finite_keys.toFinset

theorem mem_keys {k} : k ∈ X.keys ↔ ∃ x ∈ X, x k ≠ 0 :=
  X.finite_keys.mem_toFinset

theorem in_keys (X : Cut S) : X.In X.keys := by
  intro x hx k hk
  by_contra h
  exact hk (mem_keys.mpr ⟨x, hx, h⟩)

theorem in_iff {s : Set Key} : X.In s ↔ ↑X.keys ⊆ s := by
  refine ⟨?_, X.in_keys.mono⟩
  intro h k hk
  obtain ⟨x, hx, hx'⟩ := mem_keys.mp hk
  exact of_not_not fun hk => hx' (h hx k hk)

open Filter

theorem ev_place (X : Cut S) :
    ∀ᶠ K in atTop, ∃ p, X = place (Frame.keys K) p := by
  filter_upwards [eventually_ge_atTop X.keys] with K hK
  apply In.exists_place
  rw [Frame.range_keys, in_iff]
  exact hK

theorem ev_pair (X : Cut S) :
    ∀ᶠ K in atTop, ∃ p, X = place ((Frame.keys K).pair (Frame.keys K)) p := by
  classical
  filter_upwards [eventually_ge_atTop (X.keys.image Key.pop)] with K hK
  apply In.exists_place
  rw [in_iff]
  intro k hk
  have hk' : Key.pop k ∈ K := hK (Finset.mem_image_of_mem _ hk)
  cases k using Key.cases <;> simpa

theorem exists_place_pair (X : Cut S) :
    ∃ (a b : Mat) (e : Frame a) (f : Frame b), ∃ p, X = place (e.pair f) p := by
  classical
  obtain ⟨K, h⟩ := X.ev_pair.exists
  exact ⟨_, _, _, _, h⟩

/-! ## Lattice -/

@[simp] protected theorem zero_mem (X : Cut S) : 0 ∈ X := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  exact ⟨0, S.model.zero_mem p, e.pack_zero⟩

protected theorem add_mem {x y : Pt S} (X : Cut S) : x ∈ X → y ∈ X → x + y ∈ X := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  rintro ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  exact ⟨u + v, S.model.add_mem hu hv, e.pack_add ..⟩

protected theorem neg_mem {x : Pt S} (X : Cut S) : x ∈ X → -x ∈ X := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  rintro ⟨u, hu, rfl⟩
  exact ⟨-u, S.model.neg_mem hu, e.pack_neg ..⟩

instance : AddSubgroupClass (Cut S) (Pt S) where
  zero_mem := Cut.zero_mem
  add_mem := Cut.add_mem _
  neg_mem := Cut.neg_mem _

protected theorem sub_mem {x y : Pt S} (X : Cut S) : x ∈ X → y ∈ X → x - y ∈ X :=
  sub_mem

/-- A predicate suitable for forming a cut. -/
def Valid (P : Pt S → Prop) : Prop :=
  ∃ (a : Mat) (e : Frame a) (p : S.pred a), ∀ x, P x ↔ x ∈ place e p

def of (P : Pt S → Prop) (h : Valid P) : Cut S :=
  ⟨P, h⟩

theorem valid_of_place (e : Frame a) (p : S.pred a) {P : Pt S → Prop}
    (h : ∀ x, x ∈ place e p ↔ P x) : Valid P :=
  ⟨a, e, p, fun x => (h x).symm⟩

theorem mem_place_bot (e : Frame a) (x : Pt S) :
    x ∈ place e ⊥ ↔ x = 0 := by simp [mem_place, eq_comm]

theorem mem_place_inf (e : Frame a) (p q : S.pred a) (x) :
    x ∈ place e (p ⊓ q) ↔ x ∈ place e p ∧ x ∈ place e q := by
  constructor
  · intro h
    exact ⟨place_le_place.mpr inf_le_left h, place_le_place.mpr inf_le_right h⟩
  · rintro ⟨⟨u, hu, rfl⟩, hu'⟩
    exact ⟨u, (S.model.mem_inf ..).mpr ⟨hu, pack_mem_place.mp hu'⟩, rfl⟩

theorem mem_place_sup (e : Frame a) (p q : S.pred a) (x) :
    x ∈ place e (p ⊔ q) ↔ ∃ y ∈ place e p, ∃ z ∈ place e q, y + z = x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, w, hv, hw, rfl⟩ := (S.model.mem_sup ..).mp hu
    exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, (e.pack_add ..).symm⟩
  · rintro ⟨_, hy, _, hz, rfl⟩
    exact add_mem (place_le_place.mpr le_sup_left hy) (place_le_place.mpr le_sup_right hz)

instance : OrderBot (Cut S) where
  bot := of (· = 0) (valid_of_place (.single 0) ⊥ (mem_place_bot _))
  bot_le _ := by rintro _ rfl; exact zero_mem _

instance : Inhabited (Cut S) := ⟨⊥⟩

open scoped Classical in
instance : Lattice (Cut S) where
  inf X Y := of (fun x => x ∈ X ∧ x ∈ Y) (by
    obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (X.ev_place.and Y.ev_place).exists
    exact valid_of_place _ _ (mem_place_inf _ p q))
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩
  sup X Y := of (fun x => ∃ y ∈ X, ∃ z ∈ Y, y + z = x) (by
    obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (X.ev_place.and Y.ev_place).exists
    exact valid_of_place _ _ (mem_place_sup _ p q))
  le_sup_left _ _ _ hx := ⟨_, hx, _, zero_mem _, add_zero _⟩
  le_sup_right _ _ _ hx := ⟨_, zero_mem _, _, hx, zero_add _⟩
  sup_le _ _ _ h k := by
    rintro _ ⟨_, hy, _, hz, rfl⟩
    exact add_mem (h hy) (k hz)

@[simp] theorem mem_bot {x : Pt S} : x ∈ (⊥ : Cut S) ↔ x = 0 := Iff.rfl

@[simp] theorem mem_inf {x : Pt S} : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := Iff.rfl

theorem mem_sup {x : Pt S} :
    x ∈ X ⊔ Y ↔ ∃ y ∈ X, ∃ z ∈ Y, y + z = x := Iff.rfl

@[simp] theorem place_bot (e : Frame a) : place e ⊥ = (⊥ : Cut S) :=
  ext (mem_place_bot e)

theorem place_inf (e : Frame a) (p q : S.pred a) :
    place e (p ⊓ q) = place e p ⊓ place e q :=
  ext (mem_place_inf e p q)

theorem place_sup (e : Frame a) (p q : S.pred a) :
    place e (p ⊔ q) = place e p ⊔ place e q :=
  ext (mem_place_sup e p q)

/-- Uses only keys with zero stack. -/
def Bare (X : Cut S) : Prop := X.In {k | k.2 = 0}

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
