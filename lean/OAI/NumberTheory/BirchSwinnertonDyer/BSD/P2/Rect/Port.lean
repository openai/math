module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Axis

/-!
Ports: notation for specifying slots or an evaluation into one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


@[ext]
structure Port (P : Type*) [Preorder P] where
  lo : P
  hi : P
  le : lo ≤ hi

section
variable {P : Type*} [Preorder P]

namespace Port

def slot (A : Port P) : Arc P := .slot A.lo A.hi A.le

@[simp] theorem slot_mk (a b : P) (g) : (mk a b g).slot = .slot a b g := rfl

instance : Preorder (Port P) := Preorder.lift slot

theorem le_iff {A B : Port P} :
    A ≤ B ↔ A.lo ≤ B.lo ∧ A.hi ≤ B.hi := Iff.rfl

theorem slot_injective : Function.Injective (slot (P := P)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

theorem slot_mono : Monotone (slot (P := P)) := fun _ _ h => h

theorem eval (A : Port P) : sec A.hi ≤ A.slot := evalLE _
theorem conn (A : Port P) : A.slot ≤ obs A.lo := connLE _

@[simps] def map {Q : Type*} [Preorder Q] (f : P →o Q) (A : Port P) : Port Q :=
  ⟨f A.lo,f A.hi,f.monotone A.le⟩

theorem slot_map {Q : Type*} [Preorder Q] (f : P →o Q) (A : Port P) :
    (A.map f).slot = Arc.map f A.slot := rfl

end Port

/-- The point admits evaluation into this port. -/
def Reads (x : I → Arc P) (i : I) (A : Port P) : Prop :=
  x i = sec A.hi

variable {x : I → Arc P} {i j : I} {A : Port P}

namespace Reads

theorem eq (h : Reads x i A) : x i = sec A.hi := h

theorem loc (h : Reads x i A) : Loc i x x (sec A.hi) := .self' h

theorem lo (h : Reads x i A) : sec A.lo ≤ x i :=
  (secLE A.le).trans h.eq.ge

theorem slot (h : Reads x i A) : x i ≤ A.slot :=
  h.eq.le.trans A.eval

theorem eval (h : Reads x i A) : x ≤ put i x A.slot :=
  le_put h.slot

theorem put_other (h : Reads x i A) (g : i ≠ j) (a) :
    Reads (put j x a) i A := (put_ne _ _ _ g).trans h

theorem sections {B : I → P} (e : B i = A.hi) : Reads (sections B) i A := congrArg sec e

end Reads

end

section
variable {P : Type*} [Preorder P] {x : I → Arc P} {i j : I} {A B : Port P}

/-- Pair evaluation, first changing i then j. -/
theorem Reads.joint (a : Reads x i A) (b : Reads x j B) :
    x ≤ put j (put i x A.slot) B.slot :=
  le_put_of a.eval b.slot

/-- All slots. -/
def slots (A : I → Port P) : I → Arc P := fun i => (A i).slot

theorem slots_mono : Monotone (slots (P := P) (I := I)) := fun _ _ h => h

theorem eval_all {B : I → P} {A : I → Port P} (e : ∀ i, B i = (A i).hi) :
    sections B ≤ slots A :=
  fun i => (Reads.sections (e i)).slot

end

namespace Port

section
variable {P : Type*} [AddCommGroup P] [Lattice P]

/-- Pole increment read by a slot. -/
def inc (A : Port P) : P := A.hi - A.lo

variable [IsOrderedAddMonoid P]

theorem inc_nonneg (A : Port P) : 0 ≤ A.inc := sub_nonneg.mpr A.le

/-- Slot at a given top and increment. -/
def down (b : P) {p : P} (hp : 0 ≤ p) : Port P :=
  ⟨b-p,b,sub_le_self _ hp⟩

/-- Slot at a given bottom and increment. -/
def up (a : P) {p : P} (hp : 0 ≤ p) : Port P :=
  ⟨a,a+p,le_add_of_nonneg_right hp⟩

variable (a : P) {p : P} (hp : 0 ≤ p)

@[simp] theorem hi_down : (down a hp).hi = a := rfl
@[simp] theorem lo_down : (down a hp).lo = a-p := rfl
@[simp] theorem hi_up : (up a hp).hi = a+p := rfl
@[simp] theorem lo_up : (up a hp).lo = a := rfl
@[simp] theorem inc_down : (down a hp).inc = p := by simp [inc]
@[simp] theorem inc_up : (up a hp).inc = p := by simp [inc]
@[simp] theorem down_inc (A : Port P) : down A.hi A.inc_nonneg = A := by ext <;> simp [inc]
@[simp] theorem up_inc (A : Port P) : up A.lo A.inc_nonneg = A := by ext <;> simp [inc]

/-- Shift the slot by an arbitrary pole. -/
@[simps] def add (A : Port P) (b : P) : Port P :=
  ⟨A.lo+b,A.hi+b,add_le_add_left A.le _⟩

@[simp] theorem inc_add (A : Port P) (b : P) : (A.add b).inc = A.inc := by simp [inc]

end

section
variable {P : Type*} [Lattice P] {A B C : Port P}

def Shift (A B : Port P) : Prop := Tile A.lo A.hi B.lo B.hi

theorem Shift.tile (h : Shift A B) : Tile A.lo A.hi B.lo B.hi := h
theorem Shift.le (h : Shift A B) : A ≤ B := h.tile.shift
theorem Shift.slot (h : Shift A B) : A.slot ≤ B.slot := h.le

theorem Shift.refl (A : Port P) : Shift A A := Tile.refl A.le
theorem Shift.trans (h : Shift A B) (k : Shift B C) : Shift A C := h.tile.trans k

variable [AddCommGroup P] [IsOrderedAddMonoid P]

theorem Shift.inc (h : Shift A B) : B.inc = A.inc := h.tile.diff

theorem Shift.add {b : P} (h : Off A.inc b) : Shift A (A.add b) := h.tile_add

theorem shift_down {a b p : P} (h : Off p (b-a)) : Shift (down a h.left) (down b h.left) :=
  h.symm.tile_sub.flip

end

variable {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W]
  [Mass P W] [Flexible P] {o : W}

theorem exists_wide (A : Port P) (o : W) :
    ∃ B, Shift A B ∧ 0 ≤ mass B.lo + o := by
  obtain ⟨c,d,t,w⟩ := wide_tile o A.le
  exact ⟨⟨c,d,t.cd⟩,t,w⟩

end Port

namespace ArcLaw

variable [Preadditive C] {P W : Type*} [AddCommGroup P] [Lattice P]

section
variable [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} {z : ∀ i, Zoom P (o i)}
  {V V' : Net (I → P) C} {F G : Net (I → Arc P) C}
variable [Flexible P]

variable (hF : ArcLaw o F)
include hF

variable {i j : I} {x : I → Arc P} {A B : Port P}

theorem eval_epi (a : Reads x i A) (w : 0 ≤ mass A.lo + o i) :
    IsSplitEpi (F.go a.eval) :=
  (hF.ses_eval A.le (lp ..) a.loc (lp ..) w).splitEpi

theorem joint_epi (h : i ≠ j) (a : Reads x i A) (b : Reads x j B)
    (w : 0 ≤ mass A.lo + o i) (v : 0 ≤ mass B.lo + o j) :
    IsSplitEpi (F.go (a.joint b)) := by
  have b' := b.put_other h.symm A.slot
  have := hF.eval_epi a w
  have := hF.eval_epi b' v
  rw [F.go_via _ a.eval b'.eval]; infer_instance

end

theorem slots_iso
    [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} [Flexible P] (hF : ArcLaw o F) [Finite I]
    {A B : I → Port P} (h : ∀ i, (A i).Shift (B i)) :
    IsIso (F.go (slots_mono (show A ≤ B from fun i => (h i).le))) :=
  iso_go _ _ (fun i s => (hF i s).excision (h i).tile)

theorem eval_all_iso
    [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} [Flexible P] (hF : ArcLaw o F) [Finite I]
    {A : I → Port P} {B : I → P} (e : ∀ i, B i = (A i).hi)
    (w : ∀ i, mass (A i).inc = (mass (B i) + o i)⁺) :
    IsIso (F.go (eval_all e)) :=
  iso_go _ _ fun i s =>
    (Same.go (line F i s) (congrArg sec (e i).symm) rfl (A i).eval ((eval_all e) i)).iso
      ((hF i s).crit_eval _ (by simpa only [e i] using! w i))

end ArcLaw

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
