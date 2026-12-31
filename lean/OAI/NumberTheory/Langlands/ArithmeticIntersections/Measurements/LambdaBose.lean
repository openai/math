module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaLow
public import OAI.NumberTheory.Langlands.Bose.Measure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Identification with the limiting Bose measures. -/

@[expose] public section
noncomputable section

open Module
open scoped Real

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

theorem Λ_eq_liquid : Λ Plane = Bose.liquid := Λ_plane

theorem Λ_eq_liquid3 : Λ Bose.Space = Bose.liquid3 := by
  have h : finrank ℝ Bose.Space = 3 := by
    calc
      _ = finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv _ _ _).finrank_eq
      _ = 3 := by rw [finrank_prod, finrank_self, Complex.finrank_real_complex]
  exact Λ_three h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
