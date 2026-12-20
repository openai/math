module

public import OAI.NumberTheory.BSD.C05.Energy.Euler

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Paints.Paint

variable (P : Paint)


/-- Constructor: bilinear Euler family via reciprocity. -/
def reciprocal (f : P.Swatch → P.Swatch → P.Euler)
    (h : ∀ m n X Y, f m n X Y = f X Y m n) :
    P.Swatch →ₗ[ℝ] P.Swatch →ₗ[ℝ] P.Euler :=
  LinearMap.mk₂ ℝ f
    (by
      intros
      ext X Y
      rw [Biform.add_apply]
      rw [h, h _ _ X Y, h _ _ X Y, Biform.add_left])
    (by
      intros
      ext X Y
      rw [Biform.smul_apply]
      rw [h, h _ _ X Y, Biform.smul_left])
    (by
      intros
      ext X Y
      rw [Biform.add_apply]
      rw [h, h _ _ X Y, h _ _ X Y, Biform.add_right])
    (by
      intros
      ext X Y
      rw [Biform.smul_apply]
      rw [h, h _ _ X Y, Biform.smul_right])

/-- Outer product component of price. -/
def box : P.Swatch →ₗ[ℝ] P.Swatch →ₗ[ℝ] P.Euler :=
  P.reciprocal
    (fun m n =>
      P.euler (fun X Y => (X ⬝ₘ m) * (Y ⬝ₘ n))
        (by simp [add_mul]) (by simp [mul_assoc])
        (by simp [mul_add]) (by simp [mul_left_comm]))
    (by intro m n X Y; simp only [euler_apply]; rw [dot_comm X, dot_comm Y])

theorem box_apply (m n X Y : P.Swatch) :
    P.box m n X Y = (X ⬝ₘ m) * (Y ⬝ₘ n) := rfl

section Spark

/-- Spark pairing, before bundling bilinearity. -/
def sparkValue (m n X Y : P.Swatch) : ℝ :=
  ∑ i, P.k i * ((X i).mat * (m i).mat * (Y i).mat * (n i).mat).trace

theorem sparkValue_swap (m n X Y : P.Swatch) :
    P.sparkValue m n X Y = P.sparkValue X Y m n := by
  unfold sparkValue
  refine Finset.sum_congr rfl fun i _ => ?_
  -- transpose reads nY mX; rotate by two
  rw [← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Herm.transpose_mat]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem sparkValue_rotate (m n X Y : P.Swatch) :
    P.sparkValue m n X Y = P.sparkValue X Y n m := by
  unfold sparkValue
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Interaction component of price. -/
def spark : P.Swatch →ₗ[ℝ] P.Swatch →ₗ[ℝ] P.Euler :=
  P.reciprocal
    (fun m n =>
      P.euler (P.sparkValue m n)
        (by simp [sparkValue, add_mul, mul_add, Finset.sum_add_distrib])
        (by simp [sparkValue, Finset.mul_sum, mul_left_comm])
        (by simp [sparkValue, add_mul, mul_add, Finset.sum_add_distrib])
        (by simp [sparkValue, Finset.mul_sum, mul_left_comm]))
    (by intro m n X Y; rw [euler_apply, euler_apply, sparkValue_swap])

theorem spark_apply (m n X Y : P.Swatch) :
    P.spark m n X Y = ∑ i, P.k i * ((X i).mat * (m i).mat * (Y i).mat * (n i).mat).trace :=
  rfl

theorem spark_swap (m n X Y : P.Swatch) :
    P.spark m n X Y = P.spark X Y m n :=
  P.sparkValue_swap ..

theorem spark_symm (m n X Y : P.Swatch) :
    P.spark m n X Y = P.spark m n Y X :=
  (P.sparkValue_swap ..).trans (P.sparkValue_rotate ..)

theorem spark_comm (m n : P.Swatch) :
    P.spark m n = P.spark n m := by
  ext X Y
  rw [spark_swap, spark_symm, spark_swap]

end Spark

/-- Price in two arguments, before symmetrizing. -/
def twin : P.Swatch →ₗ[ℝ] P.Swatch →ₗ[ℝ] P.Euler :=
  P.box - P.spark

def price (m : P.Swatch) : P.Euler := P.twin m m

theorem twin_apply (m n X Y : P.Swatch) :
    P.twin m n X Y = (X ⬝ₘ m) * (Y ⬝ₘ n) - P.spark m n X Y := rfl

theorem price_apply (m X Y : P.Swatch) :
    P.price m X Y = (X ⬝ₘ m) * (Y ⬝ₘ m) - P.spark m m X Y := rfl

theorem twin_swap (m n X Y : P.Swatch) :
    P.twin m n X Y = P.twin X Y m n := by
  rw [twin_apply, twin_apply, dot_comm X, dot_comm Y, spark_swap]

theorem twin_comm (m n X Y : P.Swatch) :
    P.twin m n X Y = P.twin n m Y X := by
  rw [twin_apply, twin_apply, mul_comm, spark_symm, spark_comm]

theorem price_symm (m X Y : P.Swatch) :
    P.price m X Y = P.price m Y X :=
  P.twin_comm ..

@[simp] theorem price_zero : P.price 0 = 0 := by simp [price]

theorem price_add (m n : P.Swatch) :
    P.price (m+n) = P.price m + P.twin m n + P.twin n m + P.price n := by
  rw [price, price, price, map_add P.twin, LinearMap.add_apply, map_add, map_add, ← add_assoc]

theorem price_smul (r : ℝ) (m : P.Swatch) :
    P.price (r • m) = r^2 • P.price m := by
  simp [price, pow_two, mul_smul]

@[simp] theorem price_neg (m : P.Swatch) : P.price (-m) = P.price m := by simp [price]

@[fun_prop]
theorem continuous_price : Continuous P.price :=
  continuous_bilin P.twin continuous_id continuous_id

/-! ## On probes -/

section Probe
variable (m n : P.Swatch) (i : P.I) (x y : P.axis i → ℝ)

theorem spark_probe :
    P.spark m n (P.probe i x) (P.probe i y) =
      P.k i * ((P.mix i x y ⬝ₘ m) * (P.mix i x y ⬝ₘ n)) := by
  rw [spark_apply, Finset.sum_eq_single i]
  · rw [probe_self, probe_self, Herm.mat_outer, Herm.mat_outer, star_trivial, star_trivial,
      Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul y,
      Matrix.vecMulVec_mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (n i).transpose_mat,
      mix_dot, mix_dot]
  · intro j _ h
    simp [h]
  · simp

theorem twin_probe :
    P.twin m n (P.probe i x) (P.probe i y) =
      (P.probe i x ⬝ₘ m) * (P.probe i y ⬝ₘ n)
      - P.k i * ((P.mix i x y ⬝ₘ m) * (P.mix i x y ⬝ₘ n)) := by
  rw [twin_apply, spark_probe]

theorem price_probe :
    P.price m (P.probe i x) (P.probe i y) =
      (P.probe i x ⬝ₘ m) * (P.probe i y ⬝ₘ m) - P.k i * (P.mix i x y ⬝ₘ m)^2 := by
  rw [price_apply, spark_probe, pow_two]
end Probe

section Different
variable (m n : P.Swatch) {i j : P.I} (h : i ≠ j) (x : P.axis i → ℝ) (y : P.axis j → ℝ)
include h

theorem spark_probe_of_ne :
    P.spark m n (P.probe i x) (P.probe j y) = 0 := by
  rw [spark_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : k = i
  · subst k
    simp [h]
  · simp [e]

theorem twin_probe_of_ne :
    P.twin m n (P.probe i x) (P.probe j y) =
      (P.probe i x ⬝ₘ m) * (P.probe j y ⬝ₘ n) := by
  rw [twin_apply, spark_probe_of_ne _ _ _ h, sub_zero]

theorem price_probe_of_ne :
    P.price m (P.probe i x) (P.probe j y) =
      (P.probe i x ⬝ₘ m) * (P.probe j y ⬝ₘ m) :=
  P.twin_probe_of_ne m m h x y

end Different

theorem euler_nonneg_of_probe {e : P.Euler}
    (h : ∀ i j x y, 0 ≤ e (P.probe i x) (P.probe j y))
    {X Y : P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ e X Y := by
  induction X, hX using P.test_induction with
  | probe i x =>
    induction Y, hY using P.test_induction with
    | probe j y => exact h ..
    | add _ _ _ _ ih ih' =>
      rw [Biform.add_right]
      exact add_nonneg ih ih'
  | add _ _ _ _ ih ih' =>
    rw [Biform.add_left]
    exact add_nonneg ih ih'

/-- The spark is nonnegative on positive tests, for same coefficient m. -/
theorem spark_nonneg (m : P.Swatch)
    {X Y : P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ P.spark m m X Y := by
  refine P.euler_nonneg_of_probe ?_ hX hY
  intro i j x y
  by_cases h : i = j
  · subst j
    rw [spark_probe]
    exact mul_nonneg (P.k_pos i).le (mul_self_nonneg _)
  · exact (P.spark_probe_of_ne m m h x y).ge

/-- Price is nonnegative on positive tests, for positive coefficient. -/
theorem price_nonneg {m X Y : P.Swatch} (hm : 0 ≤ m) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ P.price m X Y := by
  refine P.euler_nonneg_of_probe ?_ hX hY
  intro i j x y
  by_cases h : i = j
  · subst j
    rw [price_probe, sub_nonneg]
    exact (mul_le_of_le_one_left (sq_nonneg _) (P.k_le i)).trans (P.mix_dot_sq_le hm i x y)
  · rw [P.price_probe_of_ne m h]
    exact mul_nonneg (P.dot_nonneg (P.probe_nonneg _ _) hm)
      (P.dot_nonneg (P.probe_nonneg _ _) hm)

end OAI.NumberTheory.BSD.Paints.Paint
