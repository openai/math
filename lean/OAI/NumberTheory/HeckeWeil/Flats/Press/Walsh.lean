module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Lane
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.LinearCombination

/-! Self-dual Walsh transform. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Walsh

variable {k l : ℕ}

/-- Sign character. -/
def flipB (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

lemma flip_add (a b : ZMod 2) : flipB (a + b) = flipB a * flipB b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [flipB, CharTwo.add_self_eq_zero]

/-- Binary dot product. -/
def dot (x y : Vec k) : ZMod 2 := ∑ i, x i * y i

/-- Character indexed by lane `x`. -/
def ch (x y : Lane k l) : ℝ := flipB (dot x.1 y.1 + dot x.2 y.2)

lemma ch_symm (x y : Lane k l) : ch x y = ch y x := by simp [ch, dot, mul_comm]

@[simp] lemma ch_zero (x : Lane k l) : ch x 0 = 1 := by simp [ch, dot, flipB]

lemma ch_add (x y z : Lane k l) : ch x (y + z) = ch x y * ch x z := by
  simp only [ch, ← flip_add, Prod.fst_add, Prod.snd_add, dot, Pi.add_apply, mul_add,
    sum_add_distrib]; rw [add_add_add_comm]

lemma ch_le (x y : Lane k l) : ch x y ≤ 1 := by unfold ch flipB; split <;> norm_num

lemma dot_e (x : Vec k) (i : Fin k) : dot x (Vec.e i) = x i := by
  simp [dot, Vec.e]

lemma ch_ext (x : Lane k l) (h : ∀ y, ch x y = 1) : x = 0 := by
  ext i
  · specialize h (Vec.e i, 0)
    norm_num [ch, dot_e, show dot x.2 0 = 0 by simp [dot], flipB] at h
    exact h
  · specialize h (0, Vec.e i)
    norm_num [ch, dot_e, show dot x.1 0 = 0 by simp [dot], flipB] at h
    exact h

lemma ch_vanish {x : Lane k l} (hx : x ≠ 0) : ∑ y, ch x y = 0 := by
  by_contra h
  apply hx
  apply ch_ext
  intro z
  have r := Equiv.sum_comp (Equiv.addLeft z) (ch x)
  simp only [Equiv.coe_addLeft, ch_add, ← mul_sum] at r
  exact (mul_left_eq_self₀.mp r).resolve_right h

/-- Unnormalized Walsh transform. -/
def cf (f : Lane k l → ℝ) (x : Lane k l) : ℝ := ∑ y, ch x y * f y

lemma delta (x y : Lane k l) :
    ∑ w, ch w x * ch w y = if x = y then (Fintype.card (Lane k l) : ℝ) else 0 := by
  split
  · subst y; simp [← ch_add, lane_sq]
  next h =>
    simp_rw [← ch_add, fun w ↦ ch_symm w (x + y)]
    exact ch_vanish (fun e => h (add_right_cancel (e.trans (lane_sq y).symm)))

variable (f : Lane k l → ℝ)

lemma inversion (x : Lane k l) : ∑ w, ch w x * cf f w =
    (Fintype.card (Lane k l) : ℝ) * f x := by
  simp only [cf, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, delta]
  simp

/-- Correlation as inverse transform of squared coefficients. -/
lemma corr (a : Lane k l) :
    (Fintype.card (Lane k l) : ℝ) * ∑ x, f x * f (a + x) =
      ∑ w, ch w a * cf f w ^ 2 := calc
  _ = ∑ x, ∑ w, ch w a * cf f w * (ch w x * f x) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, ← inversion, mul_sum]; exact sum_congr rfl fun _ _ => by rw [ch_add]; ring
  _ = _ := by rw [sum_comm]; simp [← mul_sum, cf, sq, mul_assoc]

lemma energy : ∑ w, cf f w ^ 2 =
    (Fintype.card (Lane k l) : ℝ) * ∑ x, f x ^ 2 := by simpa [sq] using (corr f 0).symm

lemma cf_zero : cf f 0 = ∑ x, f x := by
  simp [cf, ch_symm 0]

/-- Character sum on a subgroup. -/
lemma ch_positive {G : Type} [AddCommGroup G] (s : Finset G)
    (hs : ∀ y ∈ s, ∀ x, (x ∈ s ↔ x + y ∈ s))
    (c : G → ℝ) (hc : ∀ x y, c (x + y) = c x * c y) :
    0 ≤ ∑ x ∈ s, c x := by
  by_cases h : ∑ x ∈ s, c x = 0
  · exact h.ge
  refine sum_nonneg fun y hy => ?_
  have e : (∑ x ∈ s, c x) * c y = ∑ x ∈ s, c x := by
    rw [sum_mul]
    exact sum_equiv (Equiv.addRight y) (hs y hy) (fun x _ => (hc x y).symm)
  rw [(mul_left_cancel₀ h (e.trans (mul_one _).symm))]
  norm_num

end OAI.NumberTheory.HeckeWeil.Flats.Press.Walsh
