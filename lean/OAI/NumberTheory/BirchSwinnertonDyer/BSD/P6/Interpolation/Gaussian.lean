module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Gaussian circle factors
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common Polynomial

/-- Euler data at twist 1. At 2 there is no inertia invariant. -/
def gaussian : Euler Nat.Primes := fun p =>
  if p.val = 2 then 1 else X - C ((ZMod.χ₄ p.val : ℂ) / p.val)

lemma gaussian_reverse (p : Nat.Primes) :
    (gaussian p).reverse = 1 - C ((ZMod.χ₄ p.val : ℂ) / p.val) * X := by
  by_cases h : p.val = 2
  · simp [gaussian,h,show ZMod.χ₄ 2 = 0 from by decide,Euler.reverse_one]
  rw [gaussian,_root_.ite_eq_right h,Euler.reverse_X_sub_C]

lemma gaussian_good : gaussian.Good (-1) where
  monic p := by
    unfold gaussian
    split
    · exact monic_one
    · exact monic_X_sub_C _
  degree_bdd := ⟨1,fun p => by unfold gaussian; split <;> simp⟩
  root_le p x hx := by
    by_cases h : p.val = 2
    · simp [gaussian,h] at hx
    simp [gaussian,h] at hx
    have ha : |ZMod.χ₄ p.val| ≤ (1:ℤ) := (by decide : ∀ i, |ZMod.χ₄ i| ≤ (1:ℤ)) _
    rw [hx, norm_div, Real.rpow_neg_one, ← one_div, Complex.norm_natCast,
      Euler.q_natPrime, Complex.norm_intCast]
    gcongr
    exact_mod_cast ha

lemma gaussian_real : gaussian.IsReal := by
  intro p
  unfold gaussian
  split
  · simp
  · simp [Polynomial.map_sub]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
