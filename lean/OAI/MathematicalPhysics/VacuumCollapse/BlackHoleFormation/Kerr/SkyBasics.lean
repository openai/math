module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Sky model algebra

Compactified Minkowski metric in either wing sign.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Coord _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable {z : V 4} {s : ℝ}

lemma contDiffAt_sky (s : ℝ) (hz : x z < 2) :
    ContDiffAt ℝ ∞ (sky s) z :=
  Model.Family.cgShift ⟨contDiffAt_const, contDiffAt_id, hz⟩ contDiffAt_const contDiffAt_const

lemma sky_sp {w : V 4} (s : ℝ) (h : sp z = sp w) : sky s z = sky s w := by
  rw [sky, sky, Model.gShift_eq_of_sp_eq _ h]

lemma symm_sky (s : ℝ) (z : V 4) : (sky s z).IsSymm :=
  Model.symm_gShift ..

lemma bil_sky (s : ℝ) (z u v : V 4) :
    bil (sky s z) u v =
      -(x z ^ 2) * u 0 * v 0 +
      s * (u 0 * fderiv ℝ x z v + v 0 * fderiv ℝ x z u) +
      fderiv ℝ ang z u ⬝ᵥ fderiv ℝ ang z v := by
  rw [sky, Model.bil_gShift]
  simp [Model.gForm, Model.P, Model.D, Model.A, Model.q, Model.c, Model.μ,
    Model.δ, Model.θ, Model.v, Model.mass, Model.spinSq, Model.spin]

lemma bil_sky_dpolar (hz : x z < 2) (s t r : ℝ) (v : V 4) :
    bil (sky s z) (dpolar z t r 0) v =
      -(x z ^ 2) * t * v 0 + s * (t * fderiv ℝ x z v + v 0 * r) := by
  rw [bil_sky, dpolar_time, fderiv_x_dpolar hz (dotProduct_zero _),
    fderiv_ang_dpolar hz (dotProduct_zero _), zero_dotProduct, add_zero]

lemma lorentz_sky (hs : s^2 = 1) (hz : x z < 2) : Lorentz (sky s z) := by
  refine Lorentz.of_perp_pos (v := dpolar z 1 (-s) 0) (symm_sky ..) ?_ ?_
  · rw [bil_sky_dpolar hz, dpolar_time, fderiv_x_dpolar hz (dotProduct_zero _)]
    linarith only [hs, sq_nonneg (x z)]
  intro v hv hn
  rw [bil_sky_dpolar hz] at hv
  have hx : s * fderiv ℝ x z v = (x z ^ 2 + 1) * v 0 := by
    linear_combination hv + (v 0) * hs
  have ha : 0 ≤ fderiv ℝ ang z v ⬝ᵥ fderiv ℝ ang z v :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have he : bil (sky s z) v v =
      (x z ^ 2 + 2) * (v 0)^2 + fderiv ℝ ang z v ⬝ᵥ fderiv ℝ ang z v := by
    rw [bil_sky]
    linear_combination 2 * v 0 * hx
  rw [he]
  by_cases ht : v 0 = 0
  · rw [ht, mul_zero] at hx
    have hr := (mul_eq_zero.mp hx).resolve_left (by rintro rfl; norm_num at hs)
    have hpos := lt_of_le_of_ne ha fun he =>
      hn (polar_ext hz ht (by rw [hr, map_zero]) (by rw [map_zero,
        dotProduct_self_eq_zero.mp he.symm]))
    exact add_pos_of_nonneg_of_pos (by positivity) hpos
  · exact add_pos_of_pos_of_nonneg (by positivity) ha

lemma metric_sky (hs : s^2 = 1) (hz : x z < 2) : IsMetricAt ∞ (sky s) z :=
  ⟨contDiffAt_sky s hz, .of_forall (symm_sky s), (lorentz_sky hs hz).det_ne⟩

private lemma raise_eq (hs : s^2 = 1) (hz : x z < 2) {p v : V 4}
    (h : ∀ w, bil (sky s z) v w = p ⬝ᵥ w) :
    (sky s z)⁻¹ *ᵥ p = v := by
  have he : sky s z *ᵥ v = p := by
    funext i
    simpa only [bil_eq_dot (symm_sky ..), dotProduct_single_one] using h (Pi.single i 1)
  rw [← he, inv_mulVec_mulVec₀ (lorentz_sky hs hz).det_ne]

lemma sky_raise_dt (hs : s^2 = 1) (hz : x z < 2) :
    (sky s z)⁻¹ *ᵥ Pi.single 0 1 = dpolar z 0 s 0 := by
  refine raise_eq hs hz (fun v => ?_)
  rw [bil_sky_dpolar hz, single_one_dotProduct]
  linear_combination v 0 * hs

lemma sky_raise_dx (hs : s^2 = 1) (hz : x z < 2) :
    (sky s z)⁻¹ *ᵥ covX z = dpolar z s (x z ^ 2) 0 := by
  refine raise_eq hs hz (fun v => ?_)
  rw [bil_sky_dpolar hz, covX_dot]
  linear_combination (fderiv ℝ x z v) * hs

private lemma radial_zero (z : V 4) (t : ℝ) : dpolar z t 0 0 = Pi.single 0 t := by
  rw [dpolar, smul_zero, zero_smul, sub_zero]
  simpa only [sp_single_zero, Pi.single_eq_same] using tx_sp (Pi.single 0 t : V 4)

lemma pd_zero_sky (s : ℝ) (hz : x z < 2) : pd 0 (sky s) z = 0 := by
  let v : V 4 := Pi.single 0 1
  have dh : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have he : sky s ∘ (fun t : ℝ => z + t • v) = fun _ => sky s z := by
    funext t
    change sky s (z + t • v) = _
    exact sky_sp s (by rw [sp_add, sp_smul, sp_single_zero, smul_zero, add_zero])
  have hz' : x (z + (0:ℝ) • v) < 2 := by simpa using hz
  have d := ((contDiffAt_sky s hz').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dh
  rw [he, zero_smul, add_zero] at d
  exact d.unique (hasDerivAt_const ..)

private lemma pd_sky_last (s : ℝ) (hz : x z < 2) (he : x z = 0) (i j : Fin 4) :
    pd i (sky s) z j 0 = s * pd i (pd j x) z := by
  let t := (Pi.single j 1 : V 4) 0
  have h : (fun y => sky s y j 0) =ᶠ[𝓝 z]
      (fun y => -t * (x*x) y) + (fun y => s * pd j x y) := by
    filter_upwards [continuous_x.continuousAt.eventually_lt continuousAt_const hz] with y hy
    rw [← bil_single (sky s y), bil_comm (symm_sky ..), ← radial_zero y, bil_sky_dpolar hy,
      Pi.add_apply, Pi.mul_apply, pd]
    unfold t
    ring
  have dx := differentiableAt_x hz
  have dd := ((contDiffAt_x (k := 2) hz).pd (m := 1) j (by decide)).differentiableAt (by decide)
  rw [← pd_matrix_elem ((contDiffAt_sky s hz).differentiableAt (by simp)), h.pd_eq,
    pd_add ((dx.mul dx).const_mul _) (dd.const_mul _), pd_const_mul, pd_const_mul,
    pd_mul dx dx, he, mul_zero, zero_mul, add_zero, mul_zero, zero_add]

lemma hessian_sky (hs : s^2 = 1) (he : x z = 0) : hessian (sky s) x z = 0 := by
  have hz : x z < 2 := he.trans_lt (by norm_num)
  ext i j
  rw [hessian, Matrix.of_apply, Matrix.zero_apply]
  let k : V 4 := fun l =>
    pd i (sky s) z j l + pd j (sky s) z i l - pd l (sky s) z i j
  have h0 : k 0 = 2 * (s * pd i (pd j x) z) := by
    unfold k
    rw [pd_zero_sky s hz, Matrix.zero_apply, sub_zero, pd_sky_last s hz he,
      pd_sky_last s hz he, pd_comm (contDiffAt_x hz), two_mul]
  change pd i (pd j x) z - ((2:ℝ)⁻¹ • ((sky s z)⁻¹ *ᵥ k)) ⬝ᵥ covX z = 0
  rw [smul_dotProduct, smul_eq_mul, ← bil_eq_dot (lorentz_sky hs hz).inv.isSymm, bil,
    sky_raise_dx hs hz, he, zero_pow (by decide), radial_zero, dotProduct_single, h0]
  linear_combination -(pd i (pd j x) z) * hs

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
