module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
import OAI.NumberTheory.Langlands.GaussianPair

/-! # Gaussian lift formulas in comparison units -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open Arith EN ProbabilityTheory Real

variable (t : PosReal) {c : ℝ} (hc : 0 < c) (ht : t.val = c^2)
include hc ht

theorem displacement_units (d : ℝ) :
    (gaussianReal 0 (t.val * d^2).toNNReal).map (· / c) =
      gaussianReal 0 (d^2).toNNReal := by
  rw [gaussianReal_map_div_const, zero_div, ht]
  congr 1
  ext
  simp [toNNReal_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    toNNReal_of_nonneg (sq_nonneg _)]
  field_simp

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
    (G : GLift N) [G.Sound] {A : Lab K}

/-- Scores in comparison units are jointly Gaussian, all linear combinations. -/
lemma pair_units (x y : State N.gen A) (a b : ℝ) :
    ((G.flag t x).toScore.pairLaw (G.flag t y)).map
        (fun z => a*(z.1/c) + b*(z.2/c)) =
      gaussianReal 0 (a^2 * dist x 0 ^ 2 + b^2 * dist y 0 ^ 2 +
        2*a*b*pairing x y).toNNReal := by
  have sw (a x : ℝ) : a * (x / c) = a / c * x := by ring
  simp_rw [sw]
  rw [(G.pairLaw t x y).map_linear, ht]
  congr 2
  field_simp

/-- Price in comparison units; divide actual negative degree by c. -/
lemma level_units (x : State N.gen A) (hx : x ≠ 0) (s : ℝ) :
    ↑(c⁻¹ : ℝ) * (-(G.row t A).bdl.d ((G.flag t x).ge (c*s))) =
      ↑(Real.exp (-s^2/(2*dist x 0 ^ 2)) / (√(2*π)*dist x 0)) * N.height x := by
  rw [G.level t x hx, ← mul_assoc _ _ (N.height x), ← mul_assoc,
    ← EReal.coe_mul, ← EReal.coe_mul]
  congr 2
  rw [gaussianPDFReal, sub_zero,coe_toNNReal _ (mul_nonneg t.prop.le (sq_nonneg _)),
    ht, Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),
    sqrt_sq hc.le,sqrt_sq dist_nonneg]
  have dx : 0 < dist x 0 := dist_pos.mpr hx
  field_simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
