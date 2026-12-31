module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Rotor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Contact
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Contact at the target disk

Compare tilt coordinates at L and use the binomial estimate back to sharp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Real Filter
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {a : Params p}


namespace Recipe

open ArithmeticGeometry.Langlands

lemma sharp_close (n : ℕ) {x y : C p} (hy : ‖y‖ ≤ 1)
    (hc : dist x y ≤ (p:ℝ)⁻¹ ^ p ^ n) :
    ‖x.sharp - y.sharp‖ ≤ (p:ℝ)⁻¹ ^ (n+1) := by
  rw [← Tilt.norm_val_pow_eq_norm y n,
    pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hy
  have u := PadicAlg.norm_pow_pow_sub_le p n hy
    ((Tilt.coord_close_iff x y n hy).mpr (by rw [mul_one]; exact hc))
  have m (z : C p) : z.val n ^ p ^ n = z.sharp := by
    change _ = z.val 0
    simpa only [zero_add] using Tilt.val_pow_p_pow z n 0
  rwa [m, m, one_pow, mul_one] at u

lemma cut_retreat (a : Params p) (k : ℤ) :
    (cut a k) ^ ((p:ℝ)^(-k)) ≤ (p:ℝ)⁻¹ ^ p ^ (L a) := by
  have eq : (rad p k) ^ ((p:ℝ)^(-k)) = (p:ℝ)⁻¹ := by
    rw [rad, pRad, ← Real.rpow_mul (p_pos p).le, neg_mul,
      zpow_neg, mul_inv_cancel₀ (zpow_pos (p_pos p) k).ne', Real.rpow_neg_one]
  rw [cut, ← Real.rpow_natCast_mul (rad_pos ..).le, mul_comm,
    Real.rpow_mul_natCast (rad_pos ..).le, eq]
  exact pow_le_pow_of_le_one (inv_pos.mpr (p_pos p)).le (PadicAlg.pinv_lt_one _).le (by omega)

lemma contact {e : Spark p} {k : ℤ} {i} {z}
    (hc : dist z (target a e k i) ≤ cut a k) :
    Hit p k (a.depth k) z := by
  rw [hit_iff]
  constructor
  · rw [← dist_zero_right]
    have u := (rad_lt p k).le
    exact (IsUltrametricDist.dist_triangle_max _ (target a e k i) _).trans
      (max_le (hc.trans ((cut_inner ..).le.trans u)) (by
        rwa [dist_zero_right, target_norm]))
  · have u := zpow_pos (p_pos p) (-k)
    let y := F p (-k) (target a e k i)
    have yn : ‖y‖ ≤ 1 := by
      unfold y; rw [norm_F, target_norm]
      exact rpow_le_one (rad_pos ..).le (rad_lt ..).le u.le
    have sy : y.sharp = p := by
      unfold y
      rw [target, Stone.fleck, map_mul, F_neg, F_neg, map_mul, map_pow, e.sharp, one_pow, mul_one]
      exact a.stone.2
    have close : dist (F p (-k) z) y ≤ _ :=
      (dist_F ..).trans_le ((rpow_le_rpow dist_nonneg hc u.le).trans (cut_retreat ..))
    rw [norm_sub_rev, ← sy]
    refine (sharp_close _ yn close).trans ?_
    simp only [Params.depth, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast]
    rw [mul_div_cancel_right₀ _ (zpow_pos (p_pos p) _).ne', pRad,
      Real.rpow_neg (p_pos p).le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (inv_pos.mpr (p_pos p)).le
      (PadicAlg.pinv_lt_one _).le (by unfold L; omega)

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
