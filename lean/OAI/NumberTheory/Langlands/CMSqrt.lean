module

public import OAI.NumberTheory.Langlands.MaximalCM
public import Mathlib.Analysis.Real.Sqrt

/-!
# Totally positive square roots
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate ComplexOrder

theorem mem_maximalCM_of_sq_nonneg {K : Type} [Field K] [CharZero K] {x y : K}
    (ha : IsAlgebraic ℚ x) (h : ∀ σ : K →+* ℂ, 0 ≤ σ x) (hy : y ^ 2 = x) :
    y ∈ maximalCM K := by
  subst x
  refine ⟨ha.of_pow (by decide), y, fun σ => ?_⟩
  specialize h σ
  rw [map_pow, Complex.sq_nonneg_iff] at h
  exact (Complex.conj_eq_iff_im.mpr h).symm

theorem sqrt_mem_maximalCM {x : ℝ} (ha : IsAlgebraic ℚ (x : ℂ))
    (h : ∀ σ : ℂ →+* ℂ, 0 ≤ σ x) :
    (Real.sqrt x : ℂ) ∈ maximalCM ℂ := by
  have hx : 0 ≤ x := by simpa using h (RingHom.id ℂ)
  exact mem_maximalCM_of_sq_nonneg ha h (by rw [← Complex.ofReal_pow, Real.sq_sqrt hx])

theorem sqrt_natCast_mem_maximalCM (n : ℕ) :
    (Real.sqrt n : ℂ) ∈ maximalCM ℂ :=
  sqrt_mem_maximalCM (by rw [Complex.ofReal_natCast]; exact isAlgebraic_natCast _) (by simp)

end OAI.NumberTheory.Langlands
