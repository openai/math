module

public import Mathlib.Analysis.Complex.Schwarz

/-!
# Quadratic Taylor estimate on a ball
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open Filter Metric Set Asymptotics Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {f : E → F} {x y : E} {L : E →L[ℂ] F} {r B : ℝ}

lemma pitch (d : DifferentiableOn ℂ f (ball x r)) (b : ∀ z ∈ ball x r, ‖f z‖ ≤ B)
    (l : HasFDerivAt f L x) (hy : y ∈ ball x r) :
    ‖f y - f x - L (y-x)‖ ≤ 4*B * (dist y x / r)^2 := by
  let g z := f z - f x - L (z-x)
  have gx : g x = 0 := by simp [g]
  have rp : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hy)
  have m : MapsTo f (ball x r) (closedBall (f x) (2*B)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (b _ hz) (b _ (mem_ball_self rp)))
  change ‖g y‖ ≤ _
  rw [show ‖g y‖ = dist (g y) (g x) from (by rw [gx, dist_zero_right])]
  refine Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) ?_ ?_ ?_ hy
  · unfold g; fun_prop
  · intro z hz
    rw [gx,mem_closedBall,dist_zero_right]
    have s : ‖f z - f x‖ ≤ 2*B := by rw [← dist_eq_norm]; exact m hz
    have t : ‖L (z-x)‖ ≤ 2*B := by
      refine (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)).trans
        (le_div_iff₀ rp |>.mp ?_))
      · rw [← dist_eq_norm]; exact (mem_ball.mp hz).le
      · rw [← l.fderiv]; exact Complex.norm_fderiv_le_div_of_mapsTo_ball d m rp
    exact (norm_sub_le ..).trans (by linarith)
  · simp only [gx, sub_zero, pow_one]; exact l.isLittleO.norm_right

lemma derivative_of_pitch
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x - L (y-x)‖ ≤ 4*B * (dist y x / r)^2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply isLittleO_iff.mpr
  intro c cp
  have e : ∀ᶠ y in 𝓝 x, 4*B * (dist y x / r) / r < c := by
    have : ContinuousAt (fun y => 4*B * (dist y x / r) / r) x := by fun_prop
    exact this.eventually (gt_mem_nhds (by simp [cp]))
  filter_upwards [h,e] with y hy ey
  refine hy.trans ?_
  rw [← dist_eq_norm]
  convert mul_le_mul_of_nonneg_right ey.le dist_nonneg using 1
  ring

end OAI.AlgebraicGeometry.ZilberPink.Listing
