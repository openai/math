module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Tactic.LinearCombination

/-! # Arithmetic height pays window excess -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} {A : R.Bundle}

theorem height_finite {x : A.Cut} : A.height x ≠ ⊤ ↔ A.Rational x :=
  (A.height_ne_top_iff x).trans d_ne_bot

theorem Neutral.real_height (h : A.Neutral) (x : A.Cut) :
    (A.height x).toReal = -(A.d x).toReal := by
  simpa using congrArg EReal.toReal (h.coe_height x)

theorem Neutral.height_pays (h : A.Neutral)
    {ι : Type*} {v : ι → Place R} (hv : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ) (x y : A.Cut) :
    A.height (x ⊔ y) + A.height (x ⊓ y) + ENNReal.ofReal
      (∑ i ∈ t, (v i).weight * (s i).excess (a i) (b i) A x y) ≤
      A.height x + A.height y := by
  by_cases fx : A.height x = ⊤
  · rw [fx, top_add]; exact le_top
  by_cases fy : A.height y = ⊤
  · rw [fy, add_top]; exact le_top
  have hx := height_finite.mp fx
  have hy := height_finite.mp fy
  have k := sum_weight_mul_excess_le hv s t a b hx hy
  have ha := height_finite.mpr (hx.sup hy)
  have hb := height_finite.mpr (hx.inf hy)
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha,hb⟩, ENNReal.ofReal_ne_top⟩)
    (ENNReal.add_ne_top.mpr ⟨fx,fy⟩)).mp
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ha hb, ENNReal.toReal_add fx fy, ENNReal.toReal_ofReal]
  · simp only [h.real_height]
    linear_combination k
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (v i).weight_pos.le ((s i).excess_nonneg ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
