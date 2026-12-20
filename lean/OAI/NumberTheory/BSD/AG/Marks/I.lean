module

public import OAI.NumberTheory.BSD.Base

/-!
# Chosen Gaussian scalar in k
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Kalg

open Polynomial

theorem I_mem : Complex.I ∈ ShaFiniteness.alg := by
  rw [ShaFiniteness.alg, mem_algebraicClosure_iff]
  apply IsIntegral.isAlgebraic
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · simpa using monic_X_pow_add_C (R := ℚ) (n := 2) 1 (by decide)
  · simp

/-- Imaginary unit of the algebraic closure, with chosen sign. -/
def I : Kalg := ⟨Complex.I, I_mem⟩

@[simp] theorem coe_I : (I : ℂ) = Complex.I := rfl

@[simp] theorem I_sq : I ^ 2 = -1 := by
  apply Subtype.ext
  exact Complex.I_sq

end OAI.NumberTheory.BSD.Kalg
