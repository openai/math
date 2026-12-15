module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GrindInstances

/-!
Basic utilities for the kernel checker:

* small arithmetic circuits producing natural numbers; for conditions,
  zero means true, so that + is AND, × is OR
* signed differences
* testers that can fail or request more data from a tape
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Conditions -/

def eq (x y : ℕ) := x ^^^ y
def le (x y : ℕ) := x - y
def lt (x y : ℕ) := x + 1 - y
def neg (x : ℕ) := 1 - x

@[simp] theorem eq_ok (x y : ℕ) : eq x y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ y) (show x ^^^ y = 0 from h)
  · rintro rfl; exact Nat.xor_self _
@[simp] theorem le_ok (x y : ℕ) : le x y = 0 ↔ x ≤ y := Nat.sub_eq_zero_iff_le
@[simp] theorem lt_ok (x y : ℕ) : lt x y = 0 ↔ x < y := Nat.sub_eq_zero_iff_le
@[simp] theorem neg_ok (x : ℕ) : neg x = 0 ↔ x ≠ 0 := by unfold neg; omega

variable {α : Type}

/- To optimize the checker, we first inline while the recursor
is a free variable. We will eventually apply to the actual recursor;
the abstraction helps with definitional equality. -/

abbrev Recursor : Type 1 :=
  ∀ {motive : ℕ → Type}, motive 0 → (∀ n, motive n → motive (n+1)) → ∀ n, motive n

class Folds where
  natRec : Recursor

instance : Folds := ⟨@Nat.rec⟩

def branch [Folds] (c : ℕ) (yes no : α) : α :=
  Folds.natRec (motive := fun _ => α) yes (fun _ _ => no) c

theorem branch_eq (c : ℕ) (yes no : α) :
    branch c yes no = if c = 0 then yes else no := by
  cases c <;> rfl

/-! ## Signed differences -/

structure Z where
  plus : ℕ
  minus : ℕ

namespace Z

def val (x : Z) : ℤ := x.plus - (x.minus : ℤ)

def nat (n : ℕ) : Z := ⟨n, 0⟩

instance : Zero Z := ⟨nat 0⟩
instance : One Z := ⟨nat 1⟩
instance : Neg Z := ⟨fun x => ⟨x.minus, x.plus⟩⟩
instance : Add Z := ⟨fun x y => ⟨x.plus + y.plus, x.minus + y.minus⟩⟩
instance : Sub Z := ⟨fun x y => x + -y⟩
instance : Mul Z :=
  ⟨fun x y => ⟨x.plus * y.plus + x.minus * y.minus, x.plus * y.minus + x.minus * y.plus⟩⟩

def scale (n : ℕ) (x : Z) : Z :=
  ⟨n * x.plus, n * x.minus⟩

def toNat (x : Z) := x.plus - x.minus
def abs (x : Z) := x.toNat + (-x).toNat
def sq (x : Z) : ℕ := x.abs ^ 2

def half (x : Z) : Z :=
  ⟨x.plus / 2, x.minus / 2⟩

def even (x : Z) := (x.plus + x.minus) % 2

def zero (x : Z) := eq x.plus x.minus
def negative (x : Z) := lt x.plus x.minus
def le (x y : Z) := (x - y).toNat

variable (x y : Z) (n : ℕ)

@[simp] theorem val_nat : (nat n).val = n := by simp [val, nat]

@[simp] theorem val_zero : (0:Z).val = 0 := rfl
@[simp] theorem val_one : (1:Z).val = 1 := rfl

@[simp] theorem val_neg : (-x).val = -x.val := by
  unfold val
  rw [neg_sub]
  rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := by
  unfold val
  change ↑(x.plus + y.plus) - (↑(x.minus + y.minus):ℤ) = _
  omega
@[simp] theorem val_sub : (x - y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mul : (x * y).val = x.val * y.val := by
  unfold val
  change ↑(x.plus * y.plus + x.minus * y.minus) - (↑(x.plus * y.minus + x.minus * y.plus):ℤ) = _
  simp only [Nat.cast_add, Nat.cast_mul]
  grobner

@[simp] theorem val_scale : (scale n x).val = n * x.val := by
  simp [val, scale, mul_sub]

@[simp] theorem toNat_val : x.toNat = x.val.toNat := by unfold val toNat; omega

@[simp] theorem abs_val : x.abs = x.val.natAbs := by
  simp only [abs, toNat_val, val_neg]
  omega

@[simp] theorem sq_val : (x.sq : ℤ) = x.val ^ 2 := by simp [sq]

@[simp] theorem zero_ok : x.zero = 0 ↔ x.val = 0 := by simp [zero, val, sub_eq_zero]

@[simp] theorem negative_ok : x.negative = 0 ↔ x.val < 0 := by simp [negative, val]

@[simp] theorem le_ok : x.le y = 0 ↔ x.val ≤ y.val := by simp [le]

theorem even_ok {n : ℤ} (h : 2 * n = x.val) :
    x.even = 0 ∧ x.half.val = n := by
  dsimp [even, half, val]
  unfold val at h
  omega

end Z

/-! ## Testers -/

/-- On success, consume some tape (little-endian bits). A zero result
means failure. -/
abbrev Test := ℕ → ℕ

section
variable [Folds]

def reject : Test := fun _ => 0
def done : Test := fun tape => tape
def need (c : ℕ) (k : Test) : Test := branch c k reject
def ifNeeded (c : ℕ) (k : Test) : Test := branch c k done

/-- Sequence two tests, checking the first result is nonzero. -/
def both (f g : Test) : Test := fun tape =>
  Folds.natRec (motive := fun _ => ℕ) 0 (fun i _ => g (i + 1)) (f tape)

def field (bits : ℕ) (k : ℕ → Test) : Test := fun tape =>
  k (tape % 2 ^ bits) (tape >>> bits)

def loop (body : ℕ → Test) (n : ℕ) : Test :=
  Folds.natRec (motive := fun _ => Test) done (fun i rest => both (body i) rest) n

end

def Pass (f : Test) : Prop := ∃ tape, f tape ≠ 0

variable {c : ℕ} {f g : Test}

theorem noPass : ¬Pass reject := by simp [Pass, reject]

theorem Pass.need (h : Pass (need c f)) : c = 0 ∧ Pass f := by
  rw [Check.need, branch_eq] at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact False.elim (noPass h)

theorem Pass.ifNeeded (h : Pass (ifNeeded c f)) (hc : c = 0) : Pass f := by
  rwa [Check.ifNeeded, branch_eq, ite_eq_left hc] at h

theorem Pass.both (h : Pass (both f g)) : Pass f ∧ Pass g := by
  obtain ⟨tape, h⟩ := h
  unfold Check.both at h
  cases he : f tape with
  | zero => rw [he] at h; exact False.elim (h rfl)
  | succ i =>
    rw [he] at h
    exact ⟨⟨tape, by simp [he]⟩, i + 1, h⟩

theorem Pass.field {bits : ℕ} {k : ℕ → Test} (h : Pass (field bits k)) :
    ∃ n, Pass (k n) := by
  obtain ⟨_, h⟩ := h
  unfold Check.field at h
  exact ⟨_, _, h⟩

theorem Pass.loop {body : ℕ → Test} {n : ℕ} (h : Pass (loop body n))
    (i : ℕ) (hi : i < n) : Pass (body i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Pass.both
      (show Pass (Check.both (body n) (Check.loop body n)) from h)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih hr lt
    · exact hl

end OAI.NumberTheory.Beal.Mordell.Check
