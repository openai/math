module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEra

/-!
# Normalizing the angular label

A sign and a nonzero spatial covector determine the ray's angular label.
The corresponding positive root agrees, up to scaling, with the root at
the signed label.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

public section
noncomputable section

open WGeo

theorem direction_neg (s : Sense) (ξ : V 3) :
    direction (-s) (-ξ) = direction s ξ := by
  rw [direction, direction, Sense.val_neg, neg_smul_neg]

theorem direction_pos (ξ : V 3) :
    direction .pos ξ = sph.toSph ξ := by
  rw [direction, Sense.val, one_smul]

theorem rad_smul_direction_pos (ξ : V 3) :
    (rad ξ) • (direction .pos ξ).val = ξ := by
  rw [direction_pos]
  exact sph.rad_smul_incl_toSph ξ

theorem rootCov_direction (g : Mat 4 4) (s : Sense) (ξ : V 3) :
    rootCov g s ξ = (s.val * rad ξ) • rootCov g .pos (direction s ξ).val := by
  have h (u : V 3) :
      rootCov g .pos u = rad u • rootCov g .pos (direction .pos u).val := by
    rw [← Ray.rootCov_smul _ _ (rad_nonneg u), rad_smul_direction_pos]
  cases s
  · rw [Sense.val, one_mul]; exact h ξ
  · rw [Sense.val, neg_one_mul, neg_smul, ← direction_neg, ← rad_neg ξ]
    rw [← neg_eq_iff_eq_neg, ← Ray.rootCov_neg]
    exact h (-ξ)

theorem rootRay_direction (g : Mat 4 4) (s : Sense) {ξ : V 3} (hξ : ξ ≠ 0) :
    rootRay g s ξ = rootRay g .pos (direction s ξ).val := by
  have hp (u : V 3) (hu : u ≠ 0) :
      rootRay g .pos u = rootRay g .pos (direction .pos u).val :=
    (congrArg _ (rad_smul_direction_pos u)).symm.trans
      (Ray.rootRay_smul _ _ (rad_pos_iff.mpr hu) _)
  cases s
  · exact hp ξ hξ
  · rw [← direction_neg, ← Ray.rootRay_neg g .neg]
    exact hp (-ξ) (neg_ne_zero.mpr hξ)

theorem direction_cont (s : Sense) {ξ : V 3} (hξ : ξ ≠ 0) : ContinuousAt (direction s) ξ := by
  have h : s.val • ξ ≠ 0 := smul_ne_zero (by cases s <;> simp [Sense.val]) hξ
  exact (sph.continuousAt_toSph h).comp' (continuousAt_id.const_smul s.val)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
