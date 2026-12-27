module

public import Mathlib.Basic.Logic.Basic

/-!
# Transport directions
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

/-- Transport direction. -/
inductive Dir
  /-- From Y to X. -/
  | toX
  /-- From X to Y. -/
  | toY
deriving DecidableEq

namespace Dir

variable {α β : Sort*}

/-- Destination end: return the first argument if going to X, second if going to Y. -/
def dest : Dir → α → α → α
  | .toX, x, _ => x
  | .toY, _, y => y

/-- Source end: return the first argument if going to Y, second if going to X. -/
def src (o : Dir) (x y : α) := o.dest y x

variable (o : Dir) (x y : α)
@[simp] lemma dest_toX : toX.dest x y = x := rfl
@[simp] lemma dest_toY : toY.dest x y = y := rfl
@[simp] lemma src_toX : toX.src x y = y := rfl
@[simp] lemma src_toY : toY.src x y = x := rfl

@[simp] lemma dest_self : o.dest x x = x := by cases o <;> rfl
@[simp] lemma src_self : o.src x x = x := by cases o <;> rfl
@[simp] lemma dest_dest : o.dest (o.dest x y) (o.src x y) = x := by cases o <;> rfl
@[simp] lemma src_dest : o.src (o.dest x y) (o.src x y) = y := by cases o <;> rfl
@[simp] lemma dest_src : o.dest (o.src x y) (o.dest x y) = y := by cases o <;> rfl
@[simp] lemma src_src : o.src (o.src x y) (o.dest x y) = x := by cases o <;> rfl

lemma map_dest (f : α → β) : f (o.dest x y) = o.dest (f x) (f y) := by cases o <;> rfl
lemma map_src (f : α → β) : f (o.src x y) = o.src (f x) (f y) := by cases o <;> rfl

/-- Reverse direction. -/
def rev : Dir → Dir
  | .toX => .toY
  | .toY => .toX

@[simp] lemma rev_toX : toX.rev = toY := rfl
@[simp] lemma rev_toY : toY.rev = toX := rfl
@[simp] lemma rev_rev : o.rev.rev = o := by cases o <;> rfl
@[simp] lemma dest_rev : o.rev.dest x y = o.src x y := by cases o <;> rfl
@[simp] lemma src_rev : o.rev.src x y = o.dest x y := by cases o <;> rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Dir
