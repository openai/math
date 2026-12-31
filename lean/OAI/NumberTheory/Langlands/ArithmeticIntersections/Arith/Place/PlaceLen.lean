module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Length at a place
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place) {X Y Z : R.C}

theorem weight_ne_zero : v.weight ≠ 0 := v.weight_pos.ne'

@[simp] theorem weight_mul_len (X : R.C) : v.weight * v.len X = R.deg X :=
  mul_div_cancel₀ _ v.weight_ne_zero

theorem len_iso (f : IsoA X Y) : v.len X = v.len Y :=
  congrArg (· / v.weight) (R.deg_iso f)

theorem len_exact {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    v.len Y = v.len X + v.len Z := by
  rw [len, len, len, R.deg_exact h, add_div]

theorem len_nonneg (X : R.C) [IsTorsion X] : 0 ≤ v.len X :=
  div_nonneg (R.deg_nonneg X) v.weight_pos.le

@[simp] theorem len_zero : v.len 0 = 0 := by simp [len]

theorem len_eq_zero [IsTorsion X] : v.len X = 0 ↔ IsZeroA X := by
  rw [← R.deg_eq_zero, ← v.weight_mul_len, mul_eq_zero, or_iff_right v.weight_ne_zero]

@[simp] theorem len_window (a b : ℝ) : v.len (v.window a b) = width a b := by
  exact mul_left_cancel₀ v.weight_ne_zero ((v.weight_mul_len _).trans (v.deg_window ..))

@[simp] theorem len_bip (X Y : R.C) : v.len (bip X Y) = v.len X + v.len Y :=
  v.len_exact (bip.short_inl ..)

theorem len_tensor (X Y : R.C) [IsBundle X] [IsTorsion Y] :
    v.len (X ⊗ₒ Y) = R.rk X * v.len Y := by simp [len, mul_div_assoc]

theorem len_tensor_right (X Y : R.C) [IsTorsion X] [IsBundle Y] :
    v.len (X ⊗ₒ Y) = v.len X * R.rk Y := by
  rw [v.len_iso (tBraid X Y), v.len_tensor, mul_comm]

@[simp] theorem len_shift (a : ℝ) (X : R.C) [IsTorsion X] :
    v.len (v.shift a X) = v.len X := by simp [len]

@[simp] theorem len_reduce (a b : ℝ) (X : R.C) [IsBundle X] :
    v.len (v.reduce a b X) = width a b * R.rk X := by
  rw [reduce_obj, len_tensor, len_window, mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
