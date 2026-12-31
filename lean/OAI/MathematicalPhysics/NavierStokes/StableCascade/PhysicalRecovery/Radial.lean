module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecoveryDefinition
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Attr
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Spatial interpolation and movement in the radial weight -/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open scoped Analysis.VectorCalculus.FastVector

@[local trop_rule] lemma radial_pos (x : R3) : Tropical.Trop.Trigger (d x) (0 < d x) := d_pos x

open Metric

variable {x y : R3} {u : R3 → R3} {M : ℝ}

lemma radial_near (hy : ‖x - y‖ ≤ d x / 2) :
    d x / 2 ≤ d y ∧ d y ≤ 2 * d x := by
  have hx := one_le_d x
  have h := norm_le_norm_sub_add x y
  have k := norm_le_norm_sub_add y x
  rw [norm_sub_rev] at k
  unfold d at *
  constructor <;> linarith

private lemma on_ball {k : ℕ} (hm : 0 ≤ M)
    (hu : ∀ y, d x / 2 ≤ d y → d y ≤ 2 * d x → JetBoundAt k 1 (d y) u y (M / d y)) :
    JetBoundOn k 1 (d x / 2) u (closedBall x (d x / 2)) (2 * M / d x) := by
  intro y hy
  rw [mem_closedBall', dist_eq_norm] at hy
  obtain ⟨h, h'⟩ := radial_near hy
  exact ((hu y h h').shrink h).weaken (by pay [hm, h])

lemma radial_interp (hm : 0 ≤ M)
    (hu : ∀ y, d y ≤ 2 * d x → JetBoundAt 3 1 (d y) u y (M / d y))
    {ε : ℝ} (he : 0 ≤ ε)
    (small : ∀ y, d y ≤ 2 * d x → ‖u y‖ ≤ ε / d y) :
    JetBoundAt 2 1 (d x) u x (2 ^ 30 * (ε ^ (1/3 : ℝ) * M ^ (2/3 : ℝ)) / d x) := by
  have lo : ∀ y ∈ closedBall x (d x / 2), ‖u y‖ ≤ 2 * ε / d x := by
    intro y hy
    rw [mem_closedBall', dist_eq_norm] at hy
    obtain ⟨h, h'⟩ := radial_near hy
    exact (small y h').trans (by pay [h, he])
  have result := (on_ball hm (fun y _ => hu y)).interp (i := 2) (θ := 2/3)
    (half_pos (d_pos x)) lo (by norm_num) (by norm_num) (by norm_num)
    |>.scale (a := 2) (by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at result
  exact result.weaken (by pay [hm, he, interpCost_one_le, interpCost_pos 1])

lemma radial_move {k : ℕ} (hk : 1 ≤ k) (hm : 0 ≤ M)
    (hu : ∀ z, d x / 2 ≤ d z → d z ≤ 2 * d x → JetBoundAt k 1 (d z) u z (M / d z))
    (hy : ‖x - y‖ ≤ d x / 2) :
    ‖u x - u y‖ ≤ 4 * M / d x ^ 2 * ‖x - y‖ := by
  have hr := half_pos (d_pos x)
  exact ((on_ball hm hu).norm_sub_le hr hk (convex_closedBall ..) (mem_closedBall_self hr.le)
    (by rwa [mem_closedBall', dist_eq_norm])).trans (by pay [hm])

lemma radial_curl_move (hm : 0 ≤ M)
    (hu : ∀ z, d x / 2 ≤ d z → d z ≤ 2 * d x → JetBoundAt 2 1 (d z) u z (M / d z))
    (hy : ‖x - y‖ ≤ d x / 2) :
    ‖curl u x - curl u y‖ ≤ 64 * M / d x ^ 3 * ‖x - y‖ := by
  have hr := half_pos (d_pos x)
  have cost : pdCost 1 1 (d x / 2) = 2 / (d x / 2) := by norm_num [pdCost]
  have h : JetBoundOn 1 1 (d x / 2) (curl u) (closedBall x (d x / 2)) (32 * M / d x ^ 2) := by
    intro z hz
    exact ((on_ball hm hu z hz).curl hr).weaken (by pay [cost, hm])
  exact (h.norm_sub_le hr le_rfl (convex_closedBall ..) (mem_closedBall_self hr.le)
    (by rwa [mem_closedBall', dist_eq_norm])).trans (by pay [hm])

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
