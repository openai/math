module
public import OAI.NumberTheory.BSD.C08.Slot.Defs
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Banks and enlargements

For a collection of positions `ι`, a bank has objects indexed by positions
on the left, and likewise on the right. Study joint operations on matched
left-right pairs by specifying one operation per possible pair of positions,
not depending on the rest of the matching.

A bank can be freely enlarged, tensoring each object with some spectator via
chosen identifications (use Slots). This allows us to use stabilized algebraic
arguments in proving matched record preservation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj HeckeWeil.AR

/-- Two families of objects, one at each position on each side. -/
structure Bank (C : Stage) (ι : Type) where
  left : ι → C.Obj
  right : ι → C.Obj
  left_pos : ∀ i, 0 < (left i).vol
  right_pos : ∀ j, 0 < (right j).vol

variable {C : Stage} {ι : Type}

namespace Bank

variable (B : Bank C ι)

/-- Left-local endomorphism families. -/
abbrev EndL := ∀ i, B.left i ⟶ₒ B.left i

/-- Right-local endomorphism families. -/
abbrev EndR := ∀ j, B.right j ⟶ₒ B.right j

def evalL (i : ι) : B.EndL →+* (B.left i ⟶ₒ B.left i) :=
  Pi.evalRingHom _ i

def evalR (j : ι) : B.EndR →+* (B.right j ⟶ₒ B.right j) :=
  Pi.evalRingHom _ j

@[simp] theorem evalL_apply (i : ι) (x) : B.evalL i x = x i := rfl
@[simp] theorem evalR_apply (j : ι) (x) : B.evalR j x = x j := rfl

variable [C.Tensor]

/-- Object at a pair of positions. -/
abbrev pair (i j : ι) := B.left i ⊗ₒ B.right j

theorem pair_pos [C.TensorVol] (i j : ι) : 0 < (B.pair i j).vol := by
  rw [pair, TensorVol.vol_tens]
  exact mul_pos (B.left_pos i) (B.right_pos j)

/-- The ring of endomorphism families on pairs. -/
abbrev End := ∀ i j, B.pair i j ⟶ₒ B.pair i j

/-- Lattice of cut families on pairs. -/
abbrev Cut := ∀ i j, (B.pair i j).Cut

def eval (i j : ι) : B.End →+* (B.pair i j ⟶ₒ B.pair i j) :=
  (Pi.evalRingHom (fun j => B.pair i j ⟶ₒ B.pair i j) j).comp (Pi.evalRingHom _ i)

@[simp] theorem eval_apply (i j : ι) (x) : B.eval i j x = x i j := rfl

/-- Inclusion of left-local families. -/
def inL : B.EndL →+* B.End :=
  RingHom.pi fun i => RingHom.pi fun j =>
    (Slot.left (B.left i) (B.right j)).end.comp (B.evalL i)

/-- Inclusion of right-local families. -/
def inR : B.EndR →+* B.End :=
  RingHom.pi fun i => RingHom.pi fun j =>
    (Slot.right (B.left i) (B.right j)).end.comp (B.evalR j)

/-- The action on position pairs is cylindrical extension. -/
theorem inL_apply (x) (i j) :
    B.inL x i j = (Slot.left (B.left i) (B.right j)).end (x i) := rfl

theorem inR_apply (x) (i j) :
    B.inR x i j = (Slot.right (B.left i) (B.right j)).end (x j) := rfl

namespace End

variable {B}

def ker (x : B.End) : B.Cut := fun i j => (x i j).ker

def range (x : B.End) : B.Cut := fun i j => (x i j).range

theorem ker_apply (x : B.End) (i j) : x.ker i j = (x i j).ker := rfl
theorem range_apply (x : B.End) (i j) : x.range i j = (x i j).range := rfl

/-- Relative rank bound (componentwise). -/
def RankLE (x : B.End) (δ : ℝ) : Prop :=
  ∀ i j, len (x i j).range ≤ δ * (B.pair i j).vol

end End

end Bank

variable [C.Tensor] {B B' B'' : Bank C ι}

/-- Enlarge *each* object independently. -/
structure Enlarge (B B' : Bank C ι) where
  left (i : ι) : Slot (B.left i) (B'.left i)
  right (j : ι) : Slot (B.right j) (B'.right j)

namespace Enlarge

@[ext] theorem ext {e f : Enlarge B B'} (hl : ∀ i, e.left i = f.left i)
    (hr : ∀ j, e.right j = f.right j) : e = f := by
  cases e; cases f; congr
  · exact funext hl
  · exact funext hr

def refl (B : Bank C ι) : Enlarge B B where
  left _ := Slot.id _
  right _ := Slot.id _

theorem refl_left (i) : (refl B).left i = .id _ := rfl
theorem refl_right (j) : (refl B).right j = .id _ := rfl

variable (e : Enlarge B B') (f : Enlarge B' B'')

def trans : Enlarge B B'' where
  left i := (f.left i).comp (e.left i)
  right j := (f.right j).comp (e.right j)

theorem trans_left (i) : (e.trans f).left i = (f.left i).comp (e.left i) := rfl
theorem trans_right (j) : (e.trans f).right j = (f.right j).comp (e.right j) := rfl

def pair (i j : ι) : Slot (B.pair i j) (B'.pair i j) :=
  (e.left i).tens (e.right j)

def pushL : B.EndL →+* B'.EndL :=
  RingHom.pi fun i => (e.left i).end.comp (B.evalL i)

def pushR : B.EndR →+* B'.EndR :=
  RingHom.pi fun j => (e.right j).end.comp (B.evalR j)

def push : B.End →+* B'.End :=
  RingHom.pi fun i => RingHom.pi fun j => (e.pair i j).end.comp (B.eval i j)

def cut : B.Cut → B'.Cut := fun U i j => (e.pair i j).cut (U i j)

theorem pushL_apply (x) (i) : e.pushL x i = (e.left i).end (x i) := rfl
theorem pushR_apply (x) (j) : e.pushR x j = (e.right j).end (x j) := rfl
theorem push_apply (x) (i j) : e.push x i j = (e.pair i j).end (x i j) := rfl
theorem cut_apply (U) (i j) : e.cut U i j = (e.pair i j).cut (U i j) := rfl

end Enlarge

end OAI.NumberTheory.BSD.MRP
