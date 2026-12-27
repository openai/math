module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Degree from the Gaussian circle

Given analytic identification of the circle's potential, compare
at zero. Common to several proof paths.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
open Common P4 P5

namespace Circle

open P3.Potential Filter MeasureTheory Real Rose
open scoped Topology

private lemma ds (S : Finset Nat.Primes) (z : ℂ) :
    gaussian.DS S z = factors.DS S z := by
  rw [Euler.DS, Euler.DS]
  exact Finset.prod_congr rfl fun p _ => by
    rw [Euler.D, gaussian_reverse, Euler.D, factors, Euler.reverse_X_sub_C]

lemma calibrate_rose (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)
    (h : restore gaussian (Φ B hs) S =ᵐ[volume]
      fun z => log ‖DirichletCharacter.LFunction dir (1+z)‖) :
    B.degree (GS.Gm ℚ) = 0 := by
  have ht : Tendsto (fun z => ‖L S z‖) (ap 0) (𝓝 (V S)) := by
    rw [show V S = ‖L S 0‖ by rw [← V_eq_L, Complex.norm_real, norm_of_nonneg (V_pos S).le]]
    refine ContinuousAt.tendsto ?_ |>.mono_left (ap_le_nhds 0)
    exact (((DirichletCharacter.differentiable_LFunction dir_ne_one).continuous.comp
      (continuous_const.add continuous_id)).continuousAt.mul
      (factors.analyticAt_DS S 0).continuousAt).norm
  have h2 := (ht.log (V_pos S).ne').const_mul 2
  suffices 2 * (log (V S) + B.degree (GS.Gm ℚ)) = 2 * log (V S) by linarith
  refine tendsto_nhds_unique_of_eventuallyEq (Rose.calibrated B hs).limit h2 ?_
  filter_upwards [h.filter_mono (ap_le_ae 0), ht.eventually_ne (V_pos S).ne'] with z hz hn
  rw [L, norm_mul] at hn ⊢
  rw [log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  rw [restore, ds] at hz
  linarith

end Circle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
