module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VIKerrPlusCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Horizon velocity and surface gravity

In the horizon-penetrating metric the characteristic velocity on the
outer horizon is angular rotation at `omega`. More quantitatively, on
nearby constant-radius surfaces we can use the null speed normal to
each cut (the root of the characteristic polynomial corresponding to
the would-be generators). The derivative of this speed at the horizon
is precisely `kappa`, giving the red-shift clock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {p z : V 4} (hp : ‖p‖ < 1/100)
include hp

lemma s_plus : s p (xPlus p) = -1 := by
  rw [s_inner _ (by rarith [(xPlus_bounds hp).1]), P_plus hp, add_zero]

section
variable (hz : x z = xPlus p)
include hz

private lemma band_plus : x z ∈ band := hz.symm ▸ xPlus_mem hp

lemma g_xx_plus : bil (g p z)⁻¹ (covX z) (covX z) = 0 := by
  rw [g_xx hp (band_plus hp hz), hz, P_plus hp, zero_div]

lemma g_tx_plus :
    bil (g p z)⁻¹ (Pi.single 0 1) (covX z) = -(A p (xPlus p) / q p z) := by
  rw [g_tx hp (band_plus hp hz), hz, s_plus hp, neg_one_mul]

lemma g_tx_plus_neg : bil (g p z)⁻¹ (Pi.single 0 1) (covX z) < 0 := by
  rw [g_tx_plus hp hz]
  exact neg_lt_zero.mpr (div_pos (A_pos ..) (q_pos ..))

lemma minSpeed_plus : minSpeed (g p z) (Pi.single 0 1) (covX z) = 0 :=
  (sliced_g hp (band_plus hp hz)).speedMetric.minSpeed_zero_iff.mpr
    ⟨g_xx_plus hp hz, (g_tx_plus_neg hp hz).le⟩

lemma minVel_plus :
    minVel (g p z) (Pi.single 0 1) (covX z) = dpolar z 1 0 (omega p ⨯₃ ang z) := by
  have hb := band_plus hp hz
  have hl := band_lt hb
  rw [minVel_eq, minCov, minSpeed_plus hp hz, zero_smul, sub_zero, g_tx_plus hp hz,
    raise_x hp hb, hz, s_plus hp, P_plus hp, zero_div]
  apply polar_ext hl
  · rw [Pi.smul_apply, frameVec_time, hz, dotProduct_zero, add_zero, mul_neg_one, smul_eq_mul,
      inv_mul_cancel₀ (neg_ne_zero.mpr (div_pos (A_pos ..) (q_pos ..)).ne'), dpolar_time]
  · rw [map_smul, dx_frameVec hl (dotProduct_zero _), smul_zero,
      fderiv_x_dpolar hl (dot_cross_self ..)]
  rw [map_smul, dang_frameVec hl (dotProduct_zero _), hz, zero_add, smul_smul,
    fderiv_ang_dpolar hl (dot_cross_self ..), omega_eq hp, map_smul, LinearMap.smul_apply, v,
    inv_neg, mul_neg_one, neg_mul_neg, inv_div, mul_comm, div_mul_div_cancel₀]
  exact (q_pos ..).ne'

end

lemma hasDerivAt_D_plus :
    HasDerivAt (D p) (-2 * (rPlus p - mass p)) (xPlus p) := by
  have a := ((hasDerivAt_pow 2 (xPlus p)).mul_const (spinSq p)).const_add 1
  have d := a.sub ((hasDerivAt_id' (xPlus p)).const_mul (2 * mass p))
  rw [Nat.cast_ofNat, show 2 - 1 = (1:ℕ) by rfl, pow_one, mul_assoc, plus_spinSq hp] at d
  rw [show -2 * (rPlus p - mass p) = 2 * (2 * mass p - rPlus p) - 2 * mass p * 1 by rarith]
  exact d

lemma hasDerivAt_P_plus :
    HasDerivAt (P p) (-2 * kappa p * A p (xPlus p)) (xPlus p) := by
  have d := (hasDerivAt_pow 2 (xPlus p)).mul (hasDerivAt_D_plus hp)
  rw [D_plus hp, mul_zero, zero_add] at d
  rw [mul_assoc, kappa_mul_A hp, mul_left_comm]
  exact d

lemma hasDerivAt_minSpeed_plus (t : ℝ) {n : V 3} (hn : rad n = 1) :
    HasDerivAt
      (fun r => minSpeed (g p (polar t r n)) (Pi.single 0 1) (covX (polar t r n)))
      (kappa p) (xPlus p) := by
  let Z r := polar t r n
  have hb := xPlus_mem hp
  have hz : x (Z (xPlus p)) = xPlus p := x_polar _ (band_lt hb) hn
  have hf : Family (fun _ => p) Z (xPlus p) :=
    ⟨contDiffAt_const, contDiffAt_polar contDiffAt_const contDiffAt_id contDiffAt_const,
      band_lt (band_plus hp hz)⟩
  refine hasDerivAt_minSpeed_root (hf.cg hp).continuousAt
    (((contDiffAt_covX hf.hz).comp _ hf.cz).continuousAt) ?_
    (g_xx_plus hp hz) (g_tx_plus_neg hp hz) ?_
  · filter_upwards [isOpen_band.mem_nhds hb] with r hr
    have e : x (Z r) = r := x_polar _ (band_lt hr) hn
    exact (sliced_g hp (e.symm ▸ hr)).speedMetric
  have d := (hasDerivAt_P_plus hp).mul
    ((hf.cq.inv (q_pos ..).ne').differentiableAt (by simp)).hasDerivAt
  rw [P_plus hp, zero_mul, add_zero] at d
  rw [g_tx_plus hp hz, div_eq_mul_inv, mul_neg, ← neg_mul (2:ℝ), ← mul_assoc, ← mul_assoc,
    mul_comm (kappa p) (-2)]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_band.mem_nhds hb] with r hr
  have e : x (Z r) = r := x_polar _ (band_lt hr) hn
  rw [g_xx hp (e.symm ▸ hr), e, div_eq_mul_inv]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
