module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistDefs
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Category.Preorder


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

variable {C : Type*} [Category* C]

namespace CategoryTheory.Functor
open _root_.CategoryTheory.Functor
variable {X : Type*} [Preorder X] (V : X ⥤ C) {i j k : X}

/-- Map attached to a comparable pair. -/
def go (h : i ≤ j) : V.obj i ⟶ V.obj j := V.map (homOfLE h)

@[reassoc (attr := simp)] theorem go_refl (h : i ≤ i) : V.go h = 𝟙 _ := V.map_id i

@[reassoc (attr := simp)]
theorem go_go (h : i ≤ j) (h' : j ≤ k) :
    V.go h ≫ V.go h' = V.go (h.trans h') := (V.map_comp _ _).symm

theorem go_eq (e : i = j) (h : i ≤ j := e.le) :
    V.go h = eqToHom (congrArg V.obj e) := by subst e; simp

/-- Factor a 'go' through a specified intermediate index. -/
@[reassoc] theorem go_via (j : X) (h : i ≤ j) (h' : j ≤ k) :
    V.go (h.trans h') = V.go h ≫ V.go h' := (V.go_go _ _).symm

@[reassoc] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.NatTrans.go_naturality {V F : X ⥤ C} (α : V ⟶ F) (h : i ≤ j) :
    V.go h ≫ α.app j = α.app i ≫ F.go h := α.naturality (homOfLE h)
end CategoryTheory.Functor

namespace BSD.P2.Rect

section Splits
variable [Preadditive C] {X Y Z : C}

/-- Injections and projections of a direct sum, by equations (no biproducts assumed). -/
structure Sums (i : X ⟶ Z) (j : Y ⟶ Z) (p : Z ⟶ X) (q : Z ⟶ Y) : Prop where
  ll : i ≫ p = 𝟙 _
  lr : i ≫ q = 0
  rl : j ≫ p = 0
  rr : j ≫ q = 𝟙 _
  total : p ≫ i + q ≫ j = 𝟙 _

/-- A direct sum. -/
def Duo (i : X ⟶ Z) (j : Y ⟶ Z) : Prop := ∃ p q, Sums i j p q

/-- A split SES. -/
def Ses (i : X ⟶ Z) (q : Z ⟶ Y) : Prop := ∃ j p, Sums i j p q

end Splits

/-- Intervals with a finite left and/or right endpoint, ordered by endpoint increase. -/
inductive Arc (P : Type*) [Preorder P]
  /-- Section `[-∞, b]`. -/
  | sec (b : P)
  /-- Full slot `[a,b]`. -/
  | slot (a b : P) (h : a ≤ b)
  /-- Obstruction `[a,+∞]`. -/
  | obs (a : P)

namespace Arc
variable {P : Type*} [Preorder P]

@[reducible] def le : Arc P → Arc P → Prop
  | sec b, sec d => b ≤ d
  | sec b, slot _ d _ => b ≤ d
  | sec _, obs _ => True
  | slot a b _, slot c d _ => a ≤ c ∧ b ≤ d
  | slot a _ _, obs c => a ≤ c
  | obs a, obs c => a ≤ c
  | _, _ => False

instance : Preorder (Arc P) where
  le := le
  le_refl := by rintro (_|_|_) <;> simp [le]
  le_trans := by
    rintro (_|_|_) (_|_|_) (_|_|_) <;> simp [le]
    all_goals first | exact fun h g => h.trans g | grind

variable {a b c d : P}

@[simp] theorem sec_le_sec : sec b ≤ sec d ↔ b ≤ d := Iff.rfl
@[simp] theorem sec_le_slot {h} : sec b ≤ slot c d h ↔ b ≤ d := Iff.rfl
@[simp] theorem sec_le_obs (b a : P) : sec b ≤ obs a := trivial
@[simp] theorem slot_le_slot {h g} : slot a b h ≤ slot c d g ↔ a ≤ c ∧ b ≤ d := Iff.rfl
@[simp] theorem slot_le_obs {h} : slot a b h ≤ obs c ↔ a ≤ c := Iff.rfl
@[simp] theorem obs_le_obs : obs a ≤ obs c ↔ a ≤ c := Iff.rfl
@[simp] theorem not_slot_le_sec {h} : ¬ slot a b h ≤ sec d := id
@[simp] theorem not_obs_le_sec : ¬ obs a ≤ sec d := id
@[simp] theorem not_obs_le_slot {h} : ¬ obs a ≤ slot c d h := id

theorem secLE (h : b ≤ d) : sec b ≤ sec d := h
theorem obsLE (h : a ≤ c) : obs a ≤ obs c := h
theorem slotLE (h : a ≤ b) (g : c ≤ d) (l : a ≤ c) (u : b ≤ d) :
    slot a b h ≤ slot c d g := ⟨l, u⟩
theorem evalLE (h : a ≤ b) : sec b ≤ slot a b h := sec_le_slot.mpr le_rfl
theorem connLE (h : a ≤ b) : slot a b h ≤ obs a := slot_le_obs.mpr le_rfl
theorem incLE (h : a ≤ b) (g : b ≤ c) :
    slot a b h ≤ slot a c (h.trans g) := slotLE _ _ le_rfl g
theorem dropLE (h : a ≤ b) (g : b ≤ c) :
    slot a c (h.trans g) ≤ slot b c g := slotLE _ _ h le_rfl

/-- Inclusion on sections. -/
def secs (P : Type*) [Preorder P] : P ⥤ Arc P := Monotone.functor fun _ _ => secLE

variable {Q : Type*} [Preorder Q]

/-- Map endpoints by an order map. -/
def map (f : P →o Q) : Arc P → Arc Q
  | sec b => sec (f b)
  | slot a b h => slot (f a) (f b) (f.monotone h)
  | obs a => obs (f a)

theorem monotone_map (f : P →o Q) : Monotone (map f) := by
  rintro (_|_|_) (_|_|_) <;> simp [map]
  all_goals first | exact fun h => f.monotone h | exact fun l u => ⟨f.monotone l, f.monotone u⟩

end Arc

/-- A lattice square, written in row order. -/
structure Tile {P : Type*} [Lattice P] (a b c d : P) : Prop where
  inf_eq : b ⊓ c = a
  sup_eq : b ⊔ c = d

open Arc

section
variable {P : Type*} [Lattice P] {a b c d : P} (h : Tile a b c d)
include h
namespace Tile

theorem ab : a ≤ b := h.inf_eq.ge.trans inf_le_left
theorem ac : a ≤ c := h.inf_eq.ge.trans inf_le_right
theorem bd : b ≤ d := le_sup_left.trans h.sup_eq.le
theorem cd : c ≤ d := le_sup_right.trans h.sup_eq.le
theorem ad : a ≤ d := h.ab.trans h.bd

theorem shift : slot a b h.ab ≤ slot c d h.cd := ⟨h.ac, h.bd⟩

theorem flip : Tile a c b d := ⟨(inf_comm _ _).trans h.inf_eq, (sup_comm _ _).trans h.sup_eq⟩

end Tile

omit h in
theorem tile (b c : P) : Tile (b ⊓ c) b c (b ⊔ c) := ⟨rfl, rfl⟩
end

/-- Availability of changes of arbitrary mass on fresh support. -/
class Flexible (P : Type*) [AddCommGroup P] [Lattice P]
    {W : outParam (Type*)} [AddCommGroup W] [Lattice W] [Mass P W] : Prop where
  fresh : ∀ (p : P), 0 ≤ p → ∀ (w : W), 0 ≤ w → ∃ q : P, 0 ≤ q ∧ mass q = w ∧ p ⊓ q = 0

/-- Extra divisibility (to thread critical intermediate depths). -/
class Fine (P : Type*) [AddCommGroup P] [Lattice P]
    {W : outParam (Type*)} [AddCommGroup W] [Lattice W] [Mass P W] : Prop where
  cut : ∀ (p : P), 0 ≤ p → ∀ (w : W), 0 ≤ w → w ≤ mass p → ∃ q : P, 0 ≤ q ∧ mass q = w ∧ q ≤ p

variable {P W : Type*} [AddCommGroup P] [Lattice P] [AddCommGroup W] [Lattice W] [Mass P W]
  [Preadditive C]

/-- Binary splitting with offset `o`. The last condition follows from the first two when
widths are linearly ordered (and fresh mass is available). -/
structure Binary (o : W) (V : P ⥤ C) : Prop where
  zero (a) : mass a + o ≤ 0 → IsZero (V.obj a)
  duo {a b c d} (t : Tile a b c d) : mass a + o = 0 → Duo (V.go t.bd) (V.go t.cd)
  same {a b} (h : a ≤ b) : (mass a + o)⁺ = (mass b + o)⁺ → IsIso (V.go h)

/-- Laws of the full-slot and obstruction calculus with offset `o`, symmetrically stated. -/
structure Arced (o : W) (V : Arc P ⥤ C) : Prop where
  null (b a) : V.go (sec_le_obs b a) = 0
  slot_zero {a b} (h : a ≤ b) : mass (b - a) = 0 → IsZero (V.obj (slot a b h))
  excision {a b c d} (t : Tile a b c d) : IsIso (V.go t.shift)
  crit_eval {a b} (h : a ≤ b) : mass (b - a) = (mass b + o)⁺ → IsIso (V.go (evalLE h))
  crit_conn {a b} (h : a ≤ b) : mass (b - a) = (mass a + o)⁻ → IsIso (V.go (connLE h))
  ses_slot {a b c} (h : a ≤ b) (g : b ≤ c) :
    Ses (V.go (incLE h g)) (V.go (dropLE h g))

/-! ## Normalization of choices -/

/-- A critical representative: via a common shift of slots,
represent slot [a,b] as sections at `s` by critical evaluation on [r,s]. -/
structure RepSlot (o : W) (a b : P) where
  r : P
  s : P
  c : P
  d : P
  fromSlot : Tile a b c d
  fromRep : Tile r s c d
  critical : mass r + o = 0

theorem RepSlot.arrow {o : W} {a b : P} (R : RepSlot o a b) :
    sec R.s ≤ slot R.c R.d R.fromSlot.cd := R.fromRep.bd

/-- A choice of representatives. -/
structure Zoom (P : Type*) [AddCommGroup P] [Lattice P] [Mass P W] (o : W) where
  atSlot {a b : P} : a ≤ b → RepSlot o a b
  top : P → P
  le_top (a : P) : a ≤ top a
  cap (a : P) : mass (top a - a) = (mass a + o)⁻

def Zoom.rep {o : W} (z : Zoom P o) : Arc P → P
  | sec b => b
  | slot _ _ h => (z.atSlot h).s
  | obs a => (z.atSlot (z.le_top a)).s

/-- The isomorphisms to representatives are just identities. -/
structure Calibrated {o : W} (z : Zoom P o) (V : Arc P ⥤ C) : Prop where
  slot_eq {a b} (h : a ≤ b) : ∃ e : V.obj (slot a b h) = V.obj (sec (z.atSlot h).s),
    V.go (z.atSlot h).fromSlot.shift = eqToHom e ≫ V.go (z.atSlot h).arrow
  obs_eq (a : P) : ∃ e : V.obj (slot a (z.top a) (z.le_top a)) = V.obj (obs a),
    V.go (connLE (z.le_top a)) = eqToHom e
omit [Preadditive C] in
theorem Calibrated.obj_rep {o : W} {z : Zoom P o} {V : Arc P ⥤ C} (h : Calibrated z V)
    (x : Arc P) : V.obj x = V.obj (sec (z.rep x)) := by
  cases x with
  | sec => rfl
  | slot _ _ g => exact (h.slot_eq g).choose
  | obs a => exact (h.obs_eq a).choose.symm.trans (h.slot_eq (z.le_top a)).choose

end BSD.P2.Rect

namespace CategoryTheory.Functor
open _root_.CategoryTheory.Functor
variable {D : Type*} [Category* D]

/-- Adjust objects of a functor using equalities. -/
def resetObj (F : D ⥤ C) (obj : D → C) (h : ∀ x, F.obj x = obj x) : D ⥤ C :=
  F.copyObj obj fun x => eqToIso (h x)

theorem resetObj_eq (F : D ⥤ C) (obj : D → C) (h : ∀ x, F.obj x = obj x) :
    F.resetObj obj h = F :=
  _root_.CategoryTheory.Functor.ext (fun x => (h x).symm) (fun _ _ _ => rfl)

variable {X : Type*} [Preorder X] {F G : X ⥤ C}

theorem eq_of_go (ho : ∀ i, F.obj i = G.obj i)
    (h : ∀ {i j} (a : i ≤ j), F.go a ≫ eqToHom (ho j) = eqToHom (ho i) ≫ G.go a) : F = G := by
  refine _root_.CategoryTheory.Functor.ext ho fun i j f => ?_
  change F.go f.le = eqToHom _ ≫ G.go f.le ≫ eqToHom _
  rw [← Category.assoc, ← h f.le, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem congr_go (h : F = G) {i j} (a : i ≤ j) :
    F.go a ≫ eqToHom (congr_obj h j) = eqToHom (congr_obj h i) ≫ G.go a := by subst h; simp
end CategoryTheory.Functor

end OAI.NumberTheory.BirchSwinnertonDyer
