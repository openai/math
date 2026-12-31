module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCurveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Curvature of empty space

Proof via the ambient model (`Cone`) and sphere chart formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace GeoCurve

open Matrix Cal ESU Set Filter
open scoped Topology ContDiff

/-! ## Disk -/

section
open scoped RealArith
variable [Hyp.API]
open Ext.EE.Spot

lemma bg_metric' (p) : IsMetricAt bg p := Hyp.isMetric_g p

lemma bg_metric (p) : Coord.IsMetricAt ∞ bg p := (bg_metric' p).real

lemma bg_ricci (p) : Coord.ricci bg p = (2 : ℝ) • eraseTime (bg p) := by
  rw [← ricci_real (bg_metric' p).nice (bg_metric' p).det_ne]
  exact Hyp.ricci_g p

lemma bg_hessian (p) : Coord.hessian bg defZ p = -defZ p • eraseTime (bg p) := by
  have hv j : pd j defZ = fun p => Hyp.v p j :=
    funext fun _ => Hyp.D_z _ j
  ext i j
  simp only [Coord.hessian, of_apply, hv,
    ← christ_real (bg_metric' p).nice]
  exact Hyp.hess_z p i j

lemma bgAdS_metric' (p) (hz : defZ p ≠ 0) : IsMetricAt bgAdS p :=
  Hyp.isMetric_G hz

lemma bgAdS_metric (p) (hz : defZ p ≠ 0) : Coord.IsMetricAt ∞ bgAdS p :=
  (bgAdS_metric' p hz).real

lemma bgAdS_ricci (p) (hz : defZ p ≠ 0) :
    Coord.ricci bgAdS p = (-3 : ℝ) • bgAdS p := by
  rw [← ricci_real (bgAdS_metric' p hz).nice (bgAdS_metric' p hz).det_ne]
  exact Hyp.ricci_G hz

omit [Hyp.API] in
private lemma scalar_trace (g : V 4 → Mat 4 4) (p) :
    Coord.scalar g p = ((g p)⁻¹ * (Coord.ricci g p)ᵀ).trace := rfl

lemma bg_scalar (p) : Coord.scalar bg p = 6 := by
  let m : Mat 4 4 := single 0 0 1
  have h : bg p * -m = m := by
    ext i j
    by_cases hi : 0 = i <;> simp [m, bg, single_apply, hi, @eq_comm _ i]
    split <;> simp
  unfold m at h
  rw [scalar_trace, bg_ricci, transpose_smul, eraseTime,
    transpose_add, (bg_metric p).isSymm.eq, transpose_single,
    ← h, Matrix.mul_smul, mul_add, ← mul_assoc,
    nonsing_inv_mul _ (bg_metric p).isUnit_det, one_mul]
  norm_num

lemma bg_weyl (p) : Coord.weyl bg p = 0 := by
  rw [Coord.weyl, sub_eq_zero, Coord.schouten, bg_scalar, bg_ricci,
    ← riemann_real (bg_metric' p).nice (bg_metric' p).det_ne]
  funext i j k l
  refine (Hyp.riemann_g p i j k l).trans ?_
  have s : Hyp.h p = eraseTime (bg p) := rfl
  have t (i k : Fin 4) :
      (single 0 0 (1 : ℝ)) i k =
        (if 0 = i then 1 else 0) * (if 0 = k then 1 else 0) := by
    rw [single_apply, ite_mul, one_mul, zero_mul, ite_and]
  simp only [kulkarni, s, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    eraseTime, Matrix.add_apply, t]
  rarith

lemma bgAdS_scalar (p) (hz : defZ p ≠ 0) : Coord.scalar bgAdS p = -12 := by
  rw [scalar_trace, bgAdS_ricci p hz, transpose_smul,
    (bgAdS_metric p hz).isSymm.eq, Matrix.mul_smul,
    nonsing_inv_mul _ (bgAdS_metric p hz).isUnit_det]
  norm_num

lemma bgAdS_riemann (p) (hz : defZ p ≠ 0) :
    Coord.riemann bgAdS p = (-1/2 : ℝ) • kulkarni (bgAdS p) (bgAdS p) := by
  rw [← riemann_real (bgAdS_metric' p hz).nice (bgAdS_metric' p hz).det_ne]
  funext i j k l
  refine (Hyp.riemann_G hz i j k l).trans ?_
  rw [show Hyp.G p = bgAdS p from rfl]
  simp only [kulkarni, Pi.smul_apply, smul_eq_mul]
  rarith

lemma bgAdS_weyl (p) (hz : defZ p ≠ 0) : Coord.weyl bgAdS p = 0 := by
  rw [Coord.weyl, sub_eq_zero, Coord.schouten, bgAdS_scalar p hz,
    bgAdS_ricci p hz, bgAdS_riemann p hz]
  funext i j k l
  simp only [kulkarni, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  rarith

lemma weyl_wall_bg (p) : (flat 4).weyl (Rep.wall bg).h.mat p = 0 := by
  rw [Mfd.weyl, Mfd.inChart_flat]
  exact bg_weyl p

lemma good_bg : (Rep.wall bg).Good ∞ tube := by
  refine Rep.good bg ⟨dirichlet_bg, dirichlet_bg.phys, fun x hx => ?_⟩
  have h : (Rep.wall bg).g.mat =ᶠ[𝓝 x] bgAdS := by
    filter_upwards [isOpen_interior.mem_nhds hx] with p hp
    rw [Lor.mat, Wall.g_cone (dirichlet_bg.pos hp)]
    rfl
  rw [Mfd.ricci, Mfd.inChart_flat]
  change Coord.ricci _ x = _
  rw [Coord.ricci_congr h, h.eq_of_nhds]
  exact bgAdS_ricci x (dirichlet_bg.pos hx).ne'

end

/-! ## Both cylinder charts -/

private lemma param_false (y : V 3) :
    (sph.stereo false).symm y = S3.mirror ((sph.stereo true).symm y) := by
  apply Subtype.ext
  apply Qext
  · rw [← S3.xyz, ← S3.xyz, S3.xyz_mirror]
    funext i
    simp only [S3.xyz, imQ, sph.val_stereo_symm, sph.param_castSucc]
  · rw [← S3.z, ← S3.z, S3.z_mirror]
    unfold S3.z reQ
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, sph.val_stereo_symm,
      sph.val_stereo_symm, sph.param_last, sph.param_last]
    simp [sph.sign]

lemma charts (p : ESU) :
    ⇑(ESU.chart p).symm = stereo.symm ∨
    ⇑(ESU.chart p).symm = mirror ∘ stereo.symm := by
  rw [show ESU.chart p =
    prodChart line S3 (line.chart 0) (sph.stereo (sph.side p.2)) from rfl]
  cases sph.side p.2
  · right
    funext x
    exact Prod.ext rfl (param_false _)
  · left; rfl

lemma eta_mul_spatial (A) :
    ESU.eta * spatialBlock A = spatialBlock A * ESU.eta := by
  ext i j
  rw [ESU.eta, diagonal_mul, mul_diagonal]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [vecT_succ, spatialBlock_zero_succ, spatialBlock_succ_zero, mul_comm]

lemma eta_eq : ESU.eta = Hyp.η4 := by
  unfold ESU.eta Hyp.η4
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pull_mirrorRot (p : ESU) : pull ESU.eta (mirrorRot p) = ESU.eta := by
  rw [pull, mul_assoc, mirrorRot_eq, eta_mul_spatial,
    ← mul_assoc, ← mirrorRot_eq, mirrorRot_transpose_mul, one_mul]

lemma coframe_mirror (p : ESU) :
    coframe (mirror p) * jac ESU ESU mirror p = mirrorRot p * coframe p := by
  conv_lhs => rw [← mul_one (jac ESU ESU mirror p), ← frame_mul_coframe p, ← mul_assoc (jac ESU ESU mirror p)]
  rw [jac_mirror, ← mul_assoc, ← mul_assoc, coframe_mul_frame, one_mul]

lemma pull_compact (p : ESU) (A : Mat 4 4) :
    pull (compact p) A = pull ESU.eta (coframe p * A) := (pull_mul ..).symm

lemma pull_mirror (p : ESU) :
    pull (compact (mirror p)) (jac ESU ESU mirror p) = compact p := by
  rw [pull_compact, coframe_mirror, pull_mul, pull_mirrorRot]
  rfl

lemma z_unstereo [Hyp.RealAPI] (x : V 4) :
    z (stereo.symm x) = defZ x := by
  rw [z, S3.z, Hyp.val_unstereo, reQ_packQ]
  rfl

lemma z_chart [Hyp.RealAPI] (p : ESU) (x : V 4) :
    z ((ESU.chart p).symm x) ^ 2 = defZ x ^ 2 := by
  rcases charts p with h|h
  · rw [h, z_unstereo]
  · rw [h, Function.comp_apply, z_mirror, neg_sq, z_unstereo]

lemma defZ_ne [Hyp.RealAPI] {p : ESU} (hz : z p ≠ 0) : defZ (ESU.chart p p) ≠ 0 := by
  apply mt (sq_eq_zero_iff.mpr)
  rw [← z_chart p, (ESU.chart p).left_inv (ESU.mem p)]
  exact pow_ne_zero _ hz

variable [Hyp.API] [Hyp.RealAPI]

lemma pull_unstereo (x : V 4) :
    pull (compact (stereo.symm x)) (jac (flat 4) ESU stereo.symm x) = bg x := by
  rw [pull_compact, Hyp.coframe_unstereo, eta_eq]
  exact Hyp.co_metric x

lemma compact_chart (p : ESU) : ESU.inChart compact (ESU.chart p) = bg := by
  funext x
  rw [Mfd.inChart, Mfd.pullback]
  rcases charts p with h|h
  · rw [h, pull_unstereo]
  · rw [h, Function.comp_apply, jac_comp x cd_mirror.cdAt cd_stereo_symm.cdAt,
      pull_mul, pull_mirror, pull_unstereo]

lemma vacuum_chart (p : ESU) : ESU.inChart vacuum (ESU.chart p) = bgAdS := by
  funext x
  rw [bgAdS, ← compact_chart p, Mfd.inChart, Mfd.inChart, Mfd.pullback,
    Mfd.pullback, vacuum, smul_pull, z_chart]

lemma compact_center (p : ESU) : bg (ESU.chart p p) = compact p := by
  rw [← compact_chart p, Mfd.inChart_center]

lemma vacuum_center (p : ESU) : bgAdS (ESU.chart p p) = vacuum p := by
  rw [← vacuum_chart p, Mfd.inChart_center]

end GeoCurve

open GeoCurve

theorem makeGeoCurveTheory [Hyp.API] [Hyp.RealAPI] : GeoCurveTheory where
  good_bg := GeoCurve.good_bg
  weyl_wall_bg := weyl_wall_bg
  bg_metric := bg_metric
  bg_ricci := bg_ricci
  bg_scalar := bg_scalar
  bg_weyl := bg_weyl
  bg_hessian := bg_hessian
  bgAdS_metric := bgAdS_metric
  bgAdS_ricci := bgAdS_ricci
  bgAdS_scalar := bgAdS_scalar
  bgAdS_weyl := bgAdS_weyl
  bgAdS_riemann := bgAdS_riemann
  compact_metricAt p := by
    rw [Mfd.isMetricAt_iff_chart (ESU.reg p) (ESU.mem p), compact_chart]
    exact bg_metric _
  compact_ricci p := by rw [Mfd.ricci, compact_chart, bg_ricci, compact_center]
  compact_scalar p := by rw [Mfd.scalar, compact_chart, bg_scalar]
  compact_weyl p := by rw [Mfd.weyl, compact_chart, bg_weyl]
  vacuum_metric p hz := by
    rw [Mfd.isMetricAt_iff_chart (ESU.reg p) (ESU.mem p), vacuum_chart]
    exact bgAdS_metric _ (defZ_ne hz)
  vacuum_ricci p hz := by
    rw [Mfd.ricci, vacuum_chart, bgAdS_ricci _ (defZ_ne hz), vacuum_center]
  vacuum_scalar p hz := by rw [Mfd.scalar, vacuum_chart, bgAdS_scalar _ (defZ_ne hz)]
  vacuum_weyl p hz := by rw [Mfd.weyl, vacuum_chart, bgAdS_weyl _ (defZ_ne hz)]
  vacuum_riemann p hz := by
    rw [Mfd.riemann, vacuum_chart, bgAdS_riemann _ (defZ_ne hz), vacuum_center]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.makeGeoCurveTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
