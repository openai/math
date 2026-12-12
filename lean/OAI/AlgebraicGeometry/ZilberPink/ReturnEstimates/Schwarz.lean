module

public import Mathlib.Analysis.Complex.Schwarz

/-!
# Ball estimates

Adapted especially from OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Second and Sidereal.Open,
using mathlib Schwarz lemmas.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Metric Real

lemma ball_dist {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x y : E} {d e : ℝ}
    (hf : DifferentiableOn ℂ f (ball x (exp (-d))))
    (hb : ∀ z ∈ ball x (exp (-d)), ‖f z‖ ≤ exp e)
    (hy : y ∈ ball x (exp (-d))) :
    dist (f y) (f x) ≤ exp (e + 1 + d) * dist y x := by
  rw [← sub_neg_eq_add,exp_sub]
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball hf (fun _ hz => ?_) hy
  refine mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
    ((add_le_add (hb _ hz) (hb _ (mem_ball_self (exp_pos _)))).trans ?_))
  rw [← mul_two,exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (1:ℝ)]) (exp_pos _).le

lemma ball_detect {f : ℂ → ℂ} {d e : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 (exp (-d))))
    (hb : ∀ z ∈ ball 0 (exp (-d)), ‖f z‖ ≤ exp e)
    {z : ℂ} (hz : z ∈ ball 0 (exp (-d))) (ne : z ≠ 0)
    (h0 : f 0 = 0) (zero : f z = 0) :
    ‖deriv f 0‖ ≤ exp (e + d + 1 + d) * ‖z‖ := by
  have h : ∀ w ∈ ball 0 (exp (-d)), ‖dslope f 0 w‖ ≤ exp (e + d) := by
    intro w hw
    rw [← sub_neg_eq_add,exp_sub]
    exact Complex.norm_dslope_le_div_of_mapsTo_ball hf (fun w hw => by
      simpa [h0] using hb w hw) hw
  have v := ball_dist
    ((Complex.differentiableOn_dslope (ball_mem_nhds 0 (exp_pos _))).mpr hf) h hz
  rw [dslope_same,dist_zero_right,dslope_of_ne _ ne,slope_def_module,zero,
    h0,sub_self,smul_zero,dist_zero_left] at v
  exact v

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
