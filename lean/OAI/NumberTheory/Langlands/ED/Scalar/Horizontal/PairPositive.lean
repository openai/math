module

public import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Positivity of the external pairing by doubling

Independent copies argument (Paper 2). We can already add two marks by
putting them on a product. In particular it is enough to check diagonal
positivity one mark at a time.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Scalar.Horizontal

open ArithmeticIntersections
open scoped ComplexOrder ComplexConjugate

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {R : Arith} {s : Scalar R} {d : Type} [Fintype d]
variable {A : Diagram d R.B}
variable (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

theorem gram_right_left (x : d → ℂ) :
    gram (s.cross A A) (rightRow x) (leftRow x) = s.pair A A x x := by
  rw [← (ha.cross hs ha).conj_gram hs]
  exact ha.pair_conj hs ha ..

theorem gram_plus (x : d → ℂ) :
    gram (s.cross A A) (leftRow x + rightRow x) (leftRow x + rightRow x) =
      2 * (gram A x x + s.pair A A x x) := by
  have h := ha.cross hs ha
  rw [h.gram_add_left hs, h.gram_add_right hs, h.gram_add_right hs,
    ha.gram_left hs ha (ha.product_cross hs ha), ha.gram_right hs ha (ha.product_cross hs ha),
    ha.gram_right_left hs, ← ha.pair_eq hs ha (ha.product_cross hs ha)]
  ring

theorem gram_minus (x : d → ℂ) :
    gram (s.cross A A) (leftRow x - rightRow x) (leftRow x - rightRow x) =
      2 * (gram A x x - s.pair A A x x) := by
  have h := ha.cross hs ha
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (rightRow x),
    h.gram_add_left hs, h.gram_add_right hs, h.gram_add_right hs,
    h.gram_smul_right hs, h.gram_smul_right hs,
    h.gram_smul_left hs, h.gram_smul_left hs, map_neg, map_one,
    ha.gram_left hs ha (ha.product_cross hs ha), ha.gram_right hs ha (ha.product_cross hs ha),
    ha.gram_right_left hs, ← ha.pair_eq hs ha (ha.product_cross hs ha)]
  ring

theorem pair_plus (x : d → ℂ) :
    s.pair (s.cross A A) (s.cross A A) (leftRow x + rightRow x) (leftRow x + rightRow x) =
      4 * s.pair A A x x := by
  rw [ha.pair_sum hs ha (ha.product_cross hs ha) (ha.cross hs ha),
    ← (ha.cross hs ha).pair_conj hs ha, ha.pair_sum hs ha (ha.product_cross hs ha) ha,
    map_add, ha.pair_conj hs ha]
  ring

variable [R.Coherent]

theorem pair_le (x : d → ℂ) : s.pair A A x x ≤ gram A x x := by
  apply sub_nonneg.mp
  have e (z : ℂ) : z = 2 * z / 2 := by ring
  rw [e (_ - _), ← ha.gram_minus hs]
  exact div_nonneg ((ha.cross hs ha).gram_nonneg hs _) (by norm_num)

private theorem amplified (x : d → ℂ) (n : ℕ) :
    0 ≤ gram A x x + n * s.pair A A x x := by
  induction n generalizing d with
  | zero => simpa using ha.gram_nonneg hs x
  | succ n ih =>
    have h := ha.cross hs ha
    have g := div_nonneg
      (add_nonneg (h.gram_nonneg hs (leftRow x + rightRow x)) (ih h (leftRow x + rightRow x)))
      (show (0:ℂ) ≤ 4 by norm_num)
    rw [ha.pair_plus hs, ha.gram_plus hs] at g
    rw [Nat.cast_succ]
    convert g using 1
    ring

theorem pair_nonneg (x : d → ℂ) : 0 ≤ s.pair A A x x :=
  Rect.nonneg_ray (ha.amplified hs x)

end OAI.NumberTheory.Langlands.ED.Scalar.Horizontal
