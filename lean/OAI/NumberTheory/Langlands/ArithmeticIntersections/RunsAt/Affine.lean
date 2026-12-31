module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Scalar calculus for affine functions. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- The function is affine on the line, with specified rate. -/
def RunsAt (f : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ x, f x = f 0 + x * k

namespace RunsAt

variable {f g : ℝ → ℝ} {k l : ℝ}

lemma sub (h : RunsAt f k) (h' : RunsAt g l) :
    RunsAt (fun x => f x - g x) (k - l) := by
  intro x
  dsimp
  rw [h x, h' x]
  ring

lemma add (h : RunsAt f k) (h' : RunsAt g l) :
    RunsAt (fun x => f x + g x) (k + l) := by
  intro x
  dsimp
  rw [h x, h' x]
  ring

lemma diff (h : RunsAt f k) (x y : ℝ) : f x - f y = (x-y) * k := by
  rw [h x,h y]
  ring

/-- A uniform upper bound forces a constant. -/
lemma zero_of_upper (h : RunsAt f k) (c : ℝ) (le : ∀ x, f x ≤ c) : k = 0 := by
  by_contra hk
  have hx := le ((c - f 0 + 1) / k)
  rw [h _, div_mul_cancel₀ _ hk] at hx
  linarith

lemma rate_eq (h : RunsAt f k) (h' : RunsAt g l) (le : ∀ x, f x ≤ g x) : k = l :=
  sub_eq_zero.mp ((h.sub h').zero_of_upper 0 (fun x => sub_nonpos.mpr (le x)))

lemma rate_lower (h : RunsAt f k) (c : ℝ)
    (le : ∀ x, 0 ≤ x → x * l - c ≤ f x - f 0) : l ≤ k := by
  by_contra! lt
  have hc := le 0 le_rfl
  have hx := le ((c+1)/(l-k)) (div_nonneg (by linarith) (sub_nonneg.mpr lt.le))
  rw [h _, add_sub_cancel_left] at hx
  linarith only [hx, div_mul_cancel₀ (c+1) (sub_ne_zero.mpr lt.ne')]

private lemma linear (a : ℝ →+ ℝ) (hm : Monotone a) (x : ℝ) :
    a x = x * a 1 := by
  suffices h : ∀ y, y * a 1 ≤ a y by
    have H := h (-x)
    rw [map_neg, neg_mul, neg_le_neg_iff] at H
    exact le_antisymm H (h x)
  intro y
  by_contra! hy
  have hp : 0 ≤ a 1 := (map_zero a).symm.trans_le (hm zero_le_one)
  obtain ⟨n,hn⟩ := exists_nat_gt (a 1 / (y * a 1 - a y))
  have low := hm (show ⌊(n:ℝ)*y⌋ • (1:ℝ) ≤ n • y by simpa using Int.floor_le ((n:ℝ)*y))
  rw [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul] at low
  have high := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one ((n:ℝ)*y)).le hp
  linarith only [low,high, (div_lt_iff₀ (sub_pos.mpr hy)).mp hn]

lemma of_squares (hm : Monotone f)
    (sq : ∀ u v t, u ≤ v → 0 ≤ t → f (u+t) - f u = f (v+t) - f v) :
    RunsAt f (f 1 - f 0) := by
  have sq' u v t (ht : 0 ≤ t) : f (u+t) - f u = f (v+t) - f v :=
    (le_total u v).elim (fun h => sq u v t h ht) (fun h => (sq v u t h ht).symm)
  let a : ℝ →+ ℝ := {
    toFun := fun x => f x - f 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      rcases le_total 0 y with h|h
      · have H := sq' x 0 y h
        rw [zero_add] at H
        linarith
      have H := sq' (x+y) y (-y) (neg_nonneg.mpr h)
      rw [add_neg_cancel_right, add_neg_cancel] at H
      linarith
  }
  intro x
  exact sub_eq_iff_eq_add'.mp (linear a (fun _ _ h => sub_le_sub (hm h) le_rfl) x)

end RunsAt
end OAI.NumberTheory.Langlands.ArithmeticIntersections
