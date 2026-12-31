module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Factors

/-!
# Evenness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex
open scoped ComplexOrder

open ArithmeticIntersections
open Real (pi)

lemma sqrt3 : ((Real.sqrt 3 : ℝ) : ℂ) = (3:ℂ) ^ (1/2:ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  push_cast
  rfl

lemma gauss : gaussSum chi3 ZMod.stdAddChar = I * Real.sqrt 3 := by
  rw [gaussSum, show Finset.univ = ({0,1,-1} : Finset (ZMod 3)) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show chi3 0 = 0 by rfl, map_one, show chi3 (-1) = -1 from chi3_odd]
  have h := ZMod.stdAddChar_coe (N := 3) 1
  have k := ZMod.stdAddChar_coe (N := 3) (-1)
  push_cast at h k
  let r : ℝ := pi-pi/3
  rw [h, k, show 2*(pi:ℂ)*I*1/3 = (r:ℂ)*I by unfold r; push_cast; ring,
    show 2*(pi:ℂ)*I*(-1)/3 = -(r:ℂ)*I by unfold r; push_cast; ring,
    exp_mul_I, exp_mul_I, cos_neg, sin_neg, ← ofReal_sin,
    show Real.sin r = Real.sqrt 3 / 2 by unfold r; rw [Real.sin_pi_sub, Real.sin_pi_div_three]]
  push_cast
  ring

lemma root : chi3.rootNumber = 1 := by
  rw [DirichletCharacter.rootNumber, ite_eq_right (chi3_odd.not_even _),
    pow_one, gauss, mul_div_cancel_left₀ _ I_ne_zero]
  rw [Nat.cast_ofNat, ← sqrt3, div_self (by positivity)]

lemma signXi_one_sub (u : ℂ) : signXi (1-u) = signXi u := by
  rw [signXi, signXi, chi3_primitive.completedLFunction_one_sub, chi3_quadratic.inv, root, mul_one,
    Nat.cast_ofNat, ← mul_assoc, ← cpow_add _ _ (by norm_num),
    show (1-u)/2+(u-1/2) = u/2 by ring]

lemma xi_one_sub (u : ℂ) : xi (1-u) = xi u := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

lemma annihilator_neg (z : ℂ) : annihilator (-z) = annihilator z := by
  rw [annihilator, annihilator, neg_sq, show 1/2 + -z = 1-(1/2+z) by ring,
    xi_one_sub, signXi_one_sub]

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
