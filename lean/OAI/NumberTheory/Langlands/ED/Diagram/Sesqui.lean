module

public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price

/-!
# Sesquilinearity of event prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


open scoped ComplexConjugate
variable {A : Diagram d R.B}
variable {S : Type*} [MeasurableSpace S]
variable [PencilExtension.{0}] [R.Coherent] {s : Scalar R}
variable (ha : s.Family Set.univ A) (m : A.EMeter S) (E : Set S)
include ha

theorem price_add_left (x y z) :
    A.price m (x + y) z E = A.price m x z E + A.price m y z E := by
  simp only [price, (slice_family ha m E).gram_eq, dir_add_left, map_add, add_div, smul_add]

theorem price_add_right (x y z) :
    A.price m x (y + z) E = A.price m x y E + A.price m x z E := by
  simp only [price, (slice_family ha m E).gram_eq, dir_add_right, map_add, add_div, smul_add]

theorem price_smul_left (c : ℂ) (x y) :
    A.price m (c • x) y E = c * A.price m x y E := by
  simp only [price, (slice_family ha m E).gram_eq, dir_smul_left, map_smul,
    smul_eq_mul, Complex.real_smul]
  ring

theorem price_smul_right (c : ℂ) (x y) :
    A.price m x (c • y) E = conj c * A.price m x y E := by
  simp only [price, (slice_family ha m E).gram_eq, dir_smul_right, map_smul,
    smul_eq_mul, Complex.real_smul]
  ring

omit [R.Coherent] in
theorem conj_price (x y) : conj (A.price m x y E) = A.price m y x E := by
  rw [price, price, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rcases (brank_nonneg (A.slice m E 0)).eq_or_lt with z|p
  · simp [gram, ← z]
  have b : s.Horizontal (A.slice m E) := ⟨(slice_family ha m E).pencil, p⟩
  rw [b.conj_gram ha.valid]

end OAI.NumberTheory.Langlands.ED.Diagram
