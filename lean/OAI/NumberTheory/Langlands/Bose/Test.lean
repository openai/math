module

public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Bose.ProbeBasic
public import Mathlib.Data.EReal.Operations

/-!
# Comparing probes

Work on top of an arbitrary fixed background `s`. The comparison preorder on
probe sheets tests with this background acting on products with all passive
spectators. It is thus stable under combining. For standalone comparisons,
e.g. those that will ultimately test against a fresh seam connector,
prove this for **all** backgrounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
variable {E K A : Type} [Field K] [CommRing A] [Algebra K A]

def bill (p : Price E K) (s : Back E K A) (x : Sheet E A) : EReal :=
  p.cost (s.applyTo x)

/-- Context-stable price comparison; the cheaper operand is on the left. -/
def Under (p : Price E K) (s : Back E K A) (x y : Sheet E A) : Prop :=
  ∀ z : Sheet E A, bill p s (x * z) ≤ bill p s (y * z)

/-- `Pays p s x y c`: having `x`, one can buy `y` at cost `c`. -/
def Pays (p : Price E K) (s : Back E K A) (x y : Sheet E A) (c : ℝ) : Prop :=
  ∀ z : Sheet E A, bill p s (x * y * z) ≤ bill p s (x * z) + c

/-- `Free p s x y`: having `x`, one can add `y` for free. -/
def Free (p : Price E K) (s : Back E K A) (x y : Sheet E A) : Prop :=
  Under p s (x*y) x

variable {p : Price E K} {s : Back E K A} {x y z : Sheet E A} {a c : ℝ}

@[refl] theorem Under.refl (x : Sheet E A) : Under p s x x := fun _ => le_rfl

theorem Under.trans (h : Under p s x y) (g : Under p s y z) : Under p s x z :=
  fun _ => (h _).trans (g _)

theorem Under.le (h : Under p s x y) : bill p s x ≤ bill p s y := by
  simpa only [mul_one] using h (1 : Sheet E A)

theorem Under.mul_right (h : Under p s x y) (z : Sheet E A) : Under p s (x*z) (y*z) := by
  intro u
  rw [mul_assoc, mul_assoc]
  exact h _

theorem Under.mul_left (h : Under p s x y) (z : Sheet E A) : Under p s (z*x) (z*y) := by
  rw [mul_comm z, mul_comm z]
  exact h.mul_right _

theorem Under.mul (h : Under p s x y) {z w : Sheet E A} (g : Under p s z w) :
    Under p s (x*z) (y*w) :=
  (h.mul_right z).trans (g.mul_left y)

theorem Free.under (h : Free p s x y) (hx : Under p s 1 x) : Under p s y x :=
  by simpa only [one_mul] using (hx.mul_right y).trans h

theorem Pays.le (h : Pays p s x y c) : bill p s (x*y) ≤ bill p s x + c := by
  simpa only [mul_one] using h (1 : Sheet E A)

theorem pays_zero : Pays p s x y 0 ↔ Free p s x y := by
  simp only [Pays, Free, Under, EReal.coe_zero, add_zero]

theorem Free.right (h : Free p s x y) (z : Sheet E A) : Free p s (x*z) y := by
  rw [Free, mul_right_comm]
  exact Under.mul_right h z

theorem Free.left (h : Free p s x y) (z : Sheet E A) : Free p s (z*x) y := by
  rw [mul_comm]
  exact h.right z

theorem Free.mul (h : Free p s x y) (g : Free p s x z) : Free p s x (y*z) := by
  rw [Free, ← mul_assoc]
  exact Under.trans (g.right y) h

theorem Free.one : Free p s x 1 := by rw [Free, mul_one]

theorem Free.of_append (h : Free p s x y) (g : Free p s (x*y) z)
    (hy : Under p s 1 y) : Free p s x z := by
  have a : Under p s x (x*y) := by simpa only [mul_one] using hy.mul_left x
  exact (a.mul_right z).trans (Under.trans g h)

theorem Pays.mono (h : Pays p s x y a) (hac : a ≤ c) : Pays p s x y c :=
  fun _ => (h _).trans (by gcongr)

theorem Pays.append (h : Pays p s x y a) (g : Pays p s (x*y) z c) :
    Pays p s x (y*z) (a+c) := by
  intro u
  rw [← mul_assoc, EReal.coe_add, ← add_assoc]
  exact (g u).trans (by gcongr; exact h u)

end OAI.NumberTheory.Langlands.Bose
