module

public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Adjusting projectors

Elementary ring lemmas underlying the Y construction. Intermediate notion
of projective line equality: two matrices $p,q$ are the same projector
class if $p q = q, q p = p$. The affine space of projectors in that class
admits a retraction around any one of its elements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Projector

variable {R S : Type*} [Ring R] [Ring S] {p q r : R}

/-- Same projector class. -/
def Same (p q : R) : Prop := p * q = q ∧ q * p = p

theorem Same.symm (h : Same p q) : Same q p := ⟨h.2, h.1⟩

theorem Same.trans (h : Same p q) (k : Same q r) : Same p r :=
  ⟨by rw [← k.1, ← mul_assoc, h.1], by rw [← h.2, ← mul_assoc, k.2]⟩

@[simp]
theorem same_self : Same p p ↔ p * p = p := by simp [Same]

theorem Same.idem (h : Same p q) : p * p = p := (h.trans h.symm).1

theorem Same.map (h : Same p q) (f : R →+* S) : Same (f p) (f q) :=
  ⟨by rw [← map_mul, h.1], by rw [← map_mul, h.2]⟩

/-- Projection to the module of adjustments of `p`. -/
def adjust (p x : R) : R := p * x * (1 - p)

theorem adjust_zero (p : R) : adjust p 0 = 0 := by simp [adjust]

theorem adjust_add (p x y : R) : adjust p (x + y) = adjust p x + adjust p y := by
  rw [adjust, mul_add, add_mul]; rfl

theorem adjust_sub (p x y : R) : adjust p (x - y) = adjust p x - adjust p y := by
  rw [adjust, mul_sub p x y, sub_mul]; rfl

theorem adjust_neg (p x : R) : adjust p (-x) = -adjust p x := by
  rw [adjust, mul_neg, neg_mul]; rfl

theorem same_add_adjust (hp : p * p = p) (x : R) : Same p (p + adjust p x) := by
  constructor
  · rw [mul_add, hp, adjust, ← mul_assoc, ← mul_assoc, hp]
  · rw [add_mul, hp, adjust, mul_assoc, sub_mul, one_mul, hp, sub_self, mul_zero, add_zero]

theorem same_sub_adjust (hp : p * p = p) (x : R) : Same p (p - adjust p x) := by
  rw [sub_eq_add_neg, ← adjust_neg]
  exact same_add_adjust hp _

theorem Same.adjust_eq_sub (h : Same p q) : adjust p q = q - p := by
  rw [adjust, h.1, mul_sub, mul_one, h.2]

theorem Same.adjust_fix (h : Same p q) : adjust p (q - p) = q - p := by
  rw [adjust_sub, h.adjust_eq_sub, (h.trans h.symm).adjust_eq_sub, sub_self, sub_zero]

theorem Same.adjust_double (h : Same p q) (x : R) : adjust p (adjust q x) = adjust q x := by
  let y := q + adjust q x
  have g : Same p y := h.trans (same_add_adjust h.symm.idem x)
  rw [← add_sub_cancel_left q (adjust q x), adjust_sub, g.adjust_eq_sub, h.adjust_eq_sub,
    sub_sub_sub_cancel_right]

end OAI.NumberTheory.Langlands.BlochKato.TP.Projector
