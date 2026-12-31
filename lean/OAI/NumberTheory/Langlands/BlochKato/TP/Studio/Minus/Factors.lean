module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignAPI

/-!
# An annihilator for third-root colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex _root_.MeasureTheory Set
open scoped ComplexOrder

open ArithmeticIntersections

def xi (u : ℂ) := u * (u-1) * completedRiemannZeta₀ u + 1

def signXi (u : ℂ) := (3:ℂ)^(u/2) * chi3.completedLFunction u

def annihilator (z : ℂ) := (1-z^2) * xi (1/2+z) * signXi (1/2+z)

theorem xi_eq {u : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) :
    xi u = u * (u-1) * completedRiemannZeta u := by
  rw [xi, completedRiemannZeta_eq]
  have : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  field_simp
  ring

theorem annihilates {t : ℝ} (h : completedRiemannZeta (1/2 + I*t) = 0 ∨
    chi3.completedLFunction (1/2 + I*t) = 0) : annihilator (I*t) = 0 := by
  rw [annihilator, xi_eq, signXi]
  · rcases h with h | h <;> simp only [h, mul_zero, zero_mul]
  all_goals intro e; have := congrArg re e; norm_num at this

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
