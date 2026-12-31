module
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Difference estimates over ordinary norms

Additional `pay` and `bank` rules. Opt in with
`open scoped AsymptoticField.RealDiffRules`. These estimate differences
of sums, products etc.; product estimates change the second argument
first. As with `pay`, leave slack! E.g.,

```lean
example (a b x y t : ℝ) (ha : |a| ≤ 1) (hy : |y| ≤ 1)
    (hc : |a - b| ≤ t) (hd : |x - y| ≤ t) :
    |a * x - b * y| ≤ 2 * t := by pay
```
-/

open OAI.Analysis.AsymptoticField.Tropical

public section
namespace OAI.Analysis.AsymptoticField.RealDiffRules

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

lemma self (x : E) : ‖x - x‖ = 0 := by simp

lemma add (x y a b : E) :
    ‖(x + y) - (a + b)‖ ≤ ‖x - a‖ + ‖y - b‖ := by
  rw [add_sub_add_comm]; exact norm_add_le ..

lemma sub (x y a b : E) :
    ‖(x - y) - (a - b)‖ ≤ ‖x - a‖ + ‖y - b‖ := by
  rw [sub_sub_sub_comm]; exact norm_sub_le ..

lemma smul [SMul E F] [IsBoundedSMul E F] (x y : E) (a b : F) :
    ‖x • a - y • b‖ ≤ ‖x‖ * ‖a - b‖ + ‖x - y‖ * ‖b‖ := by
  simpa only [dist_eq_norm, sub_zero] using
    (dist_triangle (x • a) (x • b) (y • b)).trans
      (add_le_add (dist_smul_pair x a b) (dist_pair_smul x y b))

lemma mul {R : Type*} [SeminormedRing R] (x y a b : R) :
    ‖x * a - y * b‖ ≤ ‖x‖ * ‖a - b‖ + ‖x - y‖ * ‖b‖ := smul x y a b

section
variable {K : Type*} [NormedField K]

lemma inv (x y : K) :
    Trop.Trigger ‖x⁻¹ - y⁻¹‖ (‖x‖ * ‖x⁻¹ - y⁻¹‖ * ‖y‖ ≤ ‖x - y‖) := by
  unfold Trop.Trigger
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [← norm_mul, ← norm_mul, mul_sub, sub_mul, mul_inv_cancel₀ hx,
    one_mul, inv_mul_cancel_right₀ hy, norm_sub_rev]

end

section
variable {K G : Type*} [NontriviallyNormedField K]
  [SeminormedAddCommGroup G] [NormedSpace K E] [NormedSpace K F] [NormedSpace K G]

lemma eval (f g : E →L[K] F) (x y : E) :
    ‖f x - g y‖ ≤ ‖f‖ * ‖x - y‖ + ‖f - g‖ * ‖y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans ?_
  rw [← map_sub]
  exact add_le_add (f.le_opNorm _) ((f - g).le_opNorm y)

lemma comp (f g : F →L[K] G) (x y : E →L[K] F) :
    ‖f.comp x - g.comp y‖ ≤ ‖f‖ * ‖x - y‖ + ‖f - g‖ * ‖y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f.comp y) _).trans ?_
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  exact add_le_add (f.opNorm_comp_le _) ((f - g).opNorm_comp_le _)

end

attribute [scoped trop_rule pay] self add sub smul mul inv eval comp
  ContinuousLinearMap.opNorm_comp_le

end OAI.Analysis.AsymptoticField.RealDiffRules
