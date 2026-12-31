module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTransit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Empty cylinder metric in disk and polar coordinates

In both north and south stereographic coordinates (in particular, in
any preferred chart), the compact metric is the disk metric `bg`.
In geodesic coordinates it is `Canvas.emptyMetric`. Consequently
transition by `polarToDisk` identifies the two models. See also
`Transit` for defining function identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

local notation "π" => Real.pi
variable {k : ℕ∞ω}

lemma vecT_eq_tx (t : ℝ) (x : V 3) : vecT t x = tx t x := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rw [vecT_succ, tx_succ]

namespace ESU
open scoped RealArith

/-- Time-negative extension by the spatial matrix. -/
def metricBlock (A : Mat 3 3) : Mat 4 4 := prodMat (-1 : Mat 1 1) A

lemma pull_metricBlock (A B : Mat 3 3) :
    pull (metricBlock A) (spatialBlock B) = metricBlock (pull A B) := by
  unfold pull metricBlock
  rw [spatialBlock_eq, prodMat_transpose, transpose_one, prodMat_mul, prodMat_mul,
    Matrix.one_mul, Matrix.mul_one]

private lemma zero_cast : (0 : Fin 4) = (0 : Fin 1).castAdd 3 := rfl

lemma metricBlock_zero_zero (A : Mat 3 3) : metricBlock A 0 0 = -1 := by
  rw [metricBlock, zero_cast, prodMat_left_left, Matrix.neg_apply, one_apply_eq]

lemma metricBlock_succ_zero (A : Mat 3 3) (i : Fin 3) :
    metricBlock A i.succ 0 = 0 := by
  rw [metricBlock, zero_cast, ← cyl_succ, prodMat_right_left]

lemma metricBlock_zero_succ (A : Mat 3 3) (i : Fin 3) :
    metricBlock A 0 i.succ = 0 := by
  rw [metricBlock, zero_cast, ← cyl_succ, prodMat_left_right]

lemma metricBlock_succ_succ (A : Mat 3 3) (i j : Fin 3) :
    metricBlock A i.succ j.succ = A i j := by
  rw [metricBlock, ← cyl_succ, ← cyl_succ, prodMat_right_right]

lemma eta_mink : eta = SmoothBranching.eta 4 := by
  unfold eta SmoothBranching.eta
  congr 1
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [vecT_succ]

lemma metricBlock_one : metricBlock 1 = eta := by
  rw [eta_mink, SmoothBranching.eta]
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [metricBlock_zero_zero, metricBlock_zero_succ, metricBlock_succ_zero,
      metricBlock_succ_succ, diagonal_apply, one_apply, Ne.symm (Fin.succ_ne_zero _)]

lemma compact_block (p : ESU) : compact p = metricBlock (sph.round p.2) := by
  change pull eta (spatialBlock (S3.coframe p.2)) = _
  rw [← metricBlock_one, pull_metricBlock, pull, Matrix.mul_one, S3.coframe_gram]

lemma compact_frame (p : ESU) : pull (compact p) (frame p) = eta := by
  rw [pull, compact]
  simp only [Matrix.mul_assoc, coframe_mul_frame, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← transpose_mul, coframe_mul_frame, transpose_one, Matrix.one_mul]

/-! ### Stereographic coordinates -/

def stereoSide (b : Bool) : OpenPartialHomeomorph ESU (V 4) :=
  prodChart line S3 (line.chart (0:ℝ)) (sph.stereo b)

lemma stereoSide_true : stereoSide true = stereo := rfl

lemma chart_eq_side (p : ESU) : ESU.chart p = stereoSide (sph.side p.2) := rfl

lemma stereoSide_apply (b : Bool) (p : ESU) :
    stereoSide b p = tx p.1 (sph.stereo b p.2) := by
  rw [← vecT_eq_tx]
  exact vprod13 (fun _ => p.1, sph.stereo b p.2)

lemma stereoSide_symm (b : Bool) (x : V 4) :
    (stereoSide b).symm x = (x 0, (sph.stereo b).symm (sp x)) :=
  congrArg (fun y => (y.1 0, (sph.stereo b).symm y.2)) (vprod13_symm x)

lemma stereoSide_target (b : Bool) : (stereoSide b).target = univ :=
  Set.eq_univ_of_forall fun _ => ⟨trivial, trivial, trivial⟩

lemma isChart_stereoSide (b : Bool) : IsChart ESU k (stereoSide b) :=
  (reg_line.isChart _).prod (sph.isChart b k)

lemma z_stereoSide_symm (b : Bool) (x : V 4) :
    z ((stereoSide b).symm x) = sph.sign b * defZ x := by
  rw [stereoSide_symm]
  exact sph.param_last b (sp x)

lemma jac_stereoSide_symm (b : Bool) (x : V 4) :
    jac (flat 4) ESU (stereoSide b).symm x =
    spatialBlock (jac (flat 3) S3 (sph.stereo b).symm (sp x)) := by
  rw [show (⇑(stereoSide b).symm) = _ from funext (stereoSide_symm b)]
  exact jac_of_space (x := x) (sph.cd_stereo_symm b 1 (space x))

lemma bg_block (x : V 4) : bg x = metricBlock (sph.factor (sp x) ^ 2 • 1) := by
  unfold bg
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [diagonal_apply, metricBlock_zero_zero, metricBlock_zero_succ,
      metricBlock_succ_zero, metricBlock_succ_succ, one_apply, Ne.symm (Fin.succ_ne_zero _)]

lemma inChart_compact_stereoSide (b : Bool) :
    ESU.inChart compact (stereoSide b) = bg := by
  funext x
  rw [Mfd.inChart, Mfd.pullback, compact_block, jac_stereoSide_symm,
    pull_metricBlock, stereoSide_symm, bg_block]
  exact congrArg metricBlock (sph.round_in_stereo b (sp x))

lemma inChart_compact (p : ESU) : ESU.inChart compact (ESU.chart p) = bg := by
  rw [chart_eq_side, inChart_compact_stereoSide]

lemma inChart_compact_stereo : ESU.inChart compact stereo = bg :=
  inChart_compact_stereoSide true

lemma pullback_stereo {p : ESU} (hp : p ∈ stereo.source) :
    ESU.pullback (flat 4) stereo bg p = compact p := by
  rw [← inChart_compact_stereo]
  exact Mfd.pullback_inChart isChart_stereo hp compact

lemma inChart_vacuum (p : ESU) :
    ESU.inChart vacuum (ESU.chart p) =
      fun x => ((defZ x) ^ 2)⁻¹ • bg x := by
  rw [chart_eq_side]
  generalize sph.side p.2 = b
  funext x
  rw [← inChart_compact_stereoSide b, Mfd.inChart, Mfd.inChart, Mfd.pullback, Mfd.pullback,
    vacuum, z_stereoSide_symm, mul_pow, pow_two (sph.sign b), sph.sign_mul_self, one_mul,
    pull, pull, Matrix.mul_smul, Matrix.smul_mul]

/-! ### Geodesic polar coordinates -/

lemma emptyMetric_block (x : V 4) :
    Canvas.emptyMetric x =
      metricBlock (S3.stretch (sp x) (Real.sinc (rad (sp x)) ^ 2)) := by
  rw [Canvas.emptyMetric, ← eta_mink, ← metricBlock_one]
  generalize Real.sinc (rad (sp x)) ^ 2 = t
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases
  all_goals
    simp [Canvas.emptyScreen, vecMulVec_apply, one_apply,
      metricBlock_zero_zero, metricBlock_zero_succ, metricBlock_succ_zero,
      metricBlock_succ_succ, Ne.symm (Fin.succ_ne_zero _), S3.stretch]
  split <;> rarith

lemma pull_expJac (x : V 4) : pull eta (expJac x) = Canvas.emptyMetric x := by
  rw [← metricBlock_one, expJac_eq, pull_metricBlock, pull, Matrix.mul_one,
    S3.expJac_gram, emptyMetric_block]
  rfl

lemma pull_logJac {p : ESU} (hp : chi p < π) :
    pull (Canvas.emptyMetric (log p)) (logJac p) = eta := by
  rw [← pull_expJac, ← pull_mul, mul_eq_one_comm.mp (logJac_expJac hp), pull,
    transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma pullback_exp :
    (flat 4).pullback ESU exp compact = Canvas.emptyMetric := by
  funext x
  rw [Mfd.pullback, jac_exp, pull_mul, compact_frame, pull_expJac]

lemma inChart_compact_log :
    ESU.inChart compact logChart = Canvas.emptyMetric := pullback_exp

lemma pullback_log {p : ESU} (hp : chi p < π) :
    ESU.pullback (flat 4) log Canvas.emptyMetric p = compact p := by
  rw [← inChart_compact_log]
  exact Mfd.pullback_inChart isChart_log hp compact

end ESU

/-! ### Transit -/

lemma isChart_polarToDisk : IsChart (flat 4) k polarToDisk :=
  ⟨fun _ hp => (cdAt_flat_iff.mpr (contDiffAt_polarToDisk hp)).cdWithinAt,
   fun _ _ => (cdAt_flat_iff.mpr contDiff_polarToDisk_symm.contDiffAt).cdWithinAt⟩

lemma det_polarToDisk_ne {x : V 4} (hx : x ∈ polarToDisk.source) :
    (jacmat polarToDisk x).det ≠ 0 := by
  rw [jacmat_eq_jac]
  exact isChart_polarToDisk.det_jac_ne hx

lemma det_polarToDisk_symm_ne (x : V 4) :
    (jacmat polarToDisk.symm x).det ≠ 0 := by
  rw [jacmat_eq_jac]
  exact isChart_polarToDisk.det_jac_symm_ne (mem_polarToDisk_target x)

open ESU in
lemma inChart_polarToDisk :
    (flat 4).inChart Canvas.emptyMetric polarToDisk = bg := by
  funext x
  have h : chi (stereo.symm x) < π := (mem_polarToDisk_target x).2
  change (flat 4).pullback (flat 4) (log ∘ stereo.symm) Canvas.emptyMetric x = _
  rw [Mfd.pullback_comp (M := flat 4) (f := stereo.symm)
    (cdAt_log h) (cd_stereo_symm x), Mfd.pullback, pullback_log h]
  exact congrFun inChart_compact_stereo x

lemma pullback_polarToDisk_symm :
    Coord.pullback polarToDisk.symm Canvas.emptyMetric = bg := by
  rw [← Mfd.pullback_flat]
  exact inChart_polarToDisk

lemma pullback_polarToDisk {x : V 4} (hx : x ∈ polarToDisk.source) :
    Coord.pullback polarToDisk bg x = Canvas.emptyMetric x := by
  rw [← inChart_polarToDisk, ← Mfd.pullback_flat]
  exact Mfd.pullback_inChart isChart_polarToDisk hx _

lemma polarToDisk_formula (x : V 4) :
    polarToDisk x =
      tx (x 0) (((1 + Real.cos (rad (sp x)))⁻¹ * Real.sinc (rad (sp x))) • sp x) := by
  rw [polarToDisk_apply, ESU.stereo_apply, vecT_eq_tx]
  change tx (x 0) ((1 + 1 * Real.cos (rad (sp x)))⁻¹ • S3.xyz (S3.exp (sp x))) = _
  rw [one_mul, S3.xyz_exp, smul_smul]

lemma polarToDisk_center {x : V 4} (hx : sp x = 0) : polarToDisk x = x := by
  rw [polarToDisk_formula, hx, smul_zero, ← hx, tx_sp]

lemma polarToDisk_wall {x : V 4} (hx : rad (sp x) = π / 2) :
    polarToDisk x = tx (x 0) (dir (sp x)) := by
  rw [polarToDisk_formula, dir, hx, Real.cos_pi_div_two, add_zero, inv_one, one_mul,
    Real.sinc_of_ne_zero (ne_of_gt Real.pi_div_two_pos), Real.sin_pi_div_two, one_div]

lemma polarToDisk_tx_wall (t : ℝ) {w : V 3} (hw : rad w = 1) :
    polarToDisk (tx t ((π / 2) • w)) = tx t w := by
  have hr : rad (sp (tx t ((π / 2) • w))) = π / 2 := by
    rw [sp_tx, rad_smul, hw, abs_of_pos Real.pi_div_two_pos, mul_one]
  rw [polarToDisk_wall hr, tx_zero, sp_tx, dir_smul Real.pi_div_two_pos, dir_eq hw]

lemma polarToDisk_tx_mem (t : ℝ) {w : V 3} (hw : rad w = 1) :
    tx t ((π / 2) • w) ∈ polarToDisk.source := by
  rw [mem_polarToDisk, sp_tx, rad_smul, hw, abs_of_pos Real.pi_div_two_pos, mul_one]
  exact half_lt_self Real.pi_pos

lemma polarToDisk_symm_wall (t : ℝ) {w : V 3} (hw : rad w = 1) :
    polarToDisk.symm (tx t w) = tx t ((π / 2) • w) := by
  rw [← polarToDisk_tx_wall t hw, polarToDisk.left_inv (polarToDisk_tx_mem t hw)]

lemma factor_polarToDisk_symm (x : V 4) :
    Canvas.factor 1 (polarToDisk.symm x) = defZ x := by
  have h := mem_polarToDisk_target x
  rw [Canvas.factor, one_mul, ← defZ_polarToDisk (polarToDisk.map_target h), polarToDisk.right_inv h]

private lemma tan_half_formula (r : ℝ) :
    Real.tan (r / 2) = (1 + Real.cos r)⁻¹ * Real.sin r := by
  conv => rhs; rw [← mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)]
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos,
    add_sub_cancel, _root_.mul_inv_rev]
  by_cases h : Real.cos (r / 2) = 0
  · simp [h]
  field_simp

lemma rad_polarToDisk {x : V 4} (hx : x ∈ polarToDisk.source) :
    rad (sp (polarToDisk x)) = Real.tan (rad (sp x) / 2) := by
  have hr := sinc_pos (rad_nonneg _) (mem_polarToDisk.mp hx)
  have hc := neg_le_iff_add_nonneg'.mp (Real.neg_one_le_cos (rad (sp x)))
  rw [polarToDisk_formula, sp_tx, rad_smul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc) hr.le),
    mul_assoc, sinc_mul_self, tan_half_formula]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
