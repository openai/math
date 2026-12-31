module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-! # Jet bounds from coordinate estimates -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound

set_option autoImplicit false

/-- From partial derivative bounds to operator-norm bounds in Cartesian coordinates. -/
public lemma of_pds {d : ℕ} (hd : 0 < d)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X d → F} {n : ℕ} {x : X d} {B : ℝ}
    (hs : CAt n f x)
    (h : ∀ w : List (Fin d), w.length ≤ n → ‖pds w f x‖ ≤ B) :
    JetBound n f x (d^n * B) := by
  refine ⟨hs, fun k hk => ?_⟩
  have hb : 0 ≤ B := (norm_nonneg _).trans (h [] (by simp))
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  conv_lhs =>
    rw [← funext (fun i => Axes.expansion (m i)), ContinuousMultilinearMap.map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => (∏ i, ‖m i‖) * B) (fun r _ => ?_)).trans ?_
  · rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, norm_prod,
      iter_axis (hs.lower (by exact_mod_cast hk))]
    exact mul_le_mul
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (m i) (r i)))
      (h _ (by simpa using hk))
      (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d from hd)) hk) hb)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound
