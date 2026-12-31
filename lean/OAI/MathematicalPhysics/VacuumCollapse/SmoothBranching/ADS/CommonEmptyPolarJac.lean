module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Differential of exp in cylinder components

`S3.expJac`, `ESU.expJac` express the differential of geodesic coordinates
in the right-invariant frame; their inverses are the corresponding
`logJac`. In space this matrix is a rotation (conjugation by exp of
half the input), with tangential stretch sinc(χ); it leaves the radial
vector and covector fixed. This also gives the volume Jacobian and the
metric in geodesic coordinates. AdS reflecting model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

local notation "π" => Real.pi
variable {k : ℕ∞ω}

/-! ### Axis stretching -/

namespace S3
open scoped RealArith

def stretch (x : V 3) (t : ℝ) : Mat 3 3 :=
  t • 1 + (1 - t) • vecMulVec (dir x) (dir x)

variable (x v : V 3) (t s : ℝ)

lemma stretch_transpose : (stretch x t)ᵀ = stretch x t := by
  rw [stretch, transpose_add, transpose_smul, transpose_smul, transpose_vecMulVec, transpose_one]

lemma stretch_one : stretch x 1 = 1 := by
  rw [stretch, sub_self, zero_smul, add_zero, one_smul]

lemma stretch_mul : stretch x (t*s) = stretch x t * stretch x s := by
  by_cases hx : x = 0
  · subst x; simp [stretch, smul_smul]; exact mul_comm _ _
  simp only [stretch, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    vecMulVec_mul_vecMulVec, rad_eq_one.mp (rad_dir hx), one_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

lemma stretch_mulVec : stretch x t *ᵥ v =
    t • v + (1 - t) • (dir x ⬝ᵥ v) • dir x := by
  rw [stretch, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

lemma stretch_dir : stretch x t *ᵥ dir x = dir x := by
  by_cases hx : x = 0
  · rw [hx, dir_zero, mulVec_zero]
  rw [stretch_mulVec, rad_eq_one.mp (rad_dir hx), one_smul, ← add_smul,
    add_sub_cancel, one_smul]

lemma stretch_det_aux (v : V 3) :
    (t • 1 + s • vecMulVec v v).det = t^2 * (t + s * (v ⬝ᵥ v)) := by
  simp only [det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    one_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_three]
  simp +decide only [↓reduceIte]
  rarith

lemma stretch_det {x : V 3} (hx : x ≠ 0) :
    (stretch x t).det = t^2 := by
  rw [stretch, stretch_det_aux, rad_eq_one.mp (rad_dir hx), mul_one, add_sub_cancel, mul_one]

/-! ### Polar derivatives -/

def expJac (x : V 3) : Mat 3 3 :=
  coframe (exp x) * jac (flat 3) S3 exp x

def logJac (q : S3) : Mat 3 3 :=
  jac S3 (flat 3) log q * frame q

lemma contDiff_expJac : ContDiff ℝ k expJac :=
  contDiff_iff_contDiffAt.mpr fun x => cmAt_flat_iff.mp ((cd_exp x).co_mat isDFrame le_rfl)

lemma cmAt_logJac {q : S3} (hq : chi q < π) :
    CmAt S3 k logJac q := (cdAt_log hq).fr_mat isDFrame le_rfl

lemma jac_exp : jac (flat 3) S3 exp x = frame (exp x) * expJac x := by
  rw [expJac, ← Matrix.mul_assoc, frame_mul_coframe, Matrix.one_mul]

lemma jac_log (q : S3) : jac S3 (flat 3) log q = logJac q * coframe q := by
  rw [logJac, Matrix.mul_assoc, frame_mul_coframe, Matrix.mul_one]

lemma logJac_expJac {q : S3} (hq : chi q < π) :
    logJac q * expJac (log q) = 1 := by
  rw [logJac, expJac, exp_log hq, Matrix.mul_assoc, ← Matrix.mul_assoc (frame _),
    frame_mul_coframe, Matrix.one_mul]
  exact isChart_log.jac_right_inv hq

lemma expJac_zero : expJac 0 = 1 := by
  rw [expJac, jac_exp_zero, exp_zero, coframe_mul_frame]

lemma expJac_smul : expJac (t • v) *ᵥ v = v := by
  rw [expJac, ← mulVec_mulVec, jac_exp_smul, coframe_frame]

lemma expJac_dir : expJac x *ᵥ dir x = dir x := by
  have h := expJac_smul (dir x) (rad x)
  rwa [rad_smul_dir] at h

lemma rotate_exp_smul : rotate (exp (t • v)) *ᵥ v = v := by
  let q := exp (t • v)
  have hz : cross3 (imQ q.1) v = 0 := by
    change cross3 (xyz (exp (t • v))) _ = _
    rw [xyz_exp, smul_cross3, smul_cross3, cross3_self, smul_zero, smul_zero]
  have he : mulQ q.1 (packQ v 0) = mulQ (packQ v 0) q.1 := by
    simp only [mulQ, imQ_packQ, reQ_packQ]

    rw [add_comm (_ • v), dotProduct_comm, mul_comm (reQ _), cross3_swap v, hz, neg_zero]
  change rotate q *ᵥ _ = _
  rw [rotate_mulVec, adj, he, mulQ_assoc, mulQ_inv_right, mulQ_one, imQ_packQ]

lemma rotate_exp_dir : rotate (exp (t • x)) *ᵥ dir x = dir x := by
  have h := rotate_exp_smul (dir x) (t * rad x)
  rwa [← smul_smul, rad_smul_dir] at h

lemma contDiff_sinc : ContDiff ℝ k Real.sinc :=
  contDiff_iff_contDiffAt.mpr fun _ => (cmAt_iff_contDiffAt line).mp <|
    cmAt_sinc (f := id) ((cmAt_iff_contDiffAt line).mpr (contDiffAt_id.pow 2))

lemma fderiv_exp_ortho {x v : V 3} (hx : x ≠ 0) (ho : dir x ⬝ᵥ v = 0) :
    fderiv ℝ (fun x => (exp x).1) x v = Real.sinc (rad x) • packQ v 0 := by
  have he : (fun x => (exp x).1) =
      fun x => (Real.sinc ∘ rad) x • pureQL x + Real.cos (rad x) • oneQ := by
    funext y
    rw [Function.comp_apply, pureQL_apply, oneQ, ← packQ_smul, ← packQ_smul, ← packQ_add,
      smul_zero, add_zero, mul_zero, zero_add, mul_one]
    rfl
  have dr := differentiableAt_rad hx
  have ds := contDiff_sinc.differentiable (show (1 : ℕ∞ω) ≠ 0 from one_ne_zero) (rad x)
  have ds' := ds.comp x dr
  rw [he, fderiv_fun_add (ds'.fun_smul pureQL.differentiableAt)
      (dr.cos.fun_smul (differentiableAt_const _)), fderiv_fun_smul ds' pureQL.differentiableAt,
    fderiv_fun_smul dr.cos (differentiableAt_const _), fderiv_cos dr,
    fderiv_comp x ds dr, pureQL.fderiv, fderiv_fun_const]
  simp [fderiv_rad hx, ho, pureQL_apply]

lemma adj_ortho (q : S3) {v : V 3} (ho : xyz q ⬝ᵥ v = 0) :
    adj q (packQ v 0) = mulQ (packQ v 0) ((q*q)⁻¹).1 := by
  change imQ q.1 ⬝ᵥ v = 0 at ho
  have he : mulQ q.1 (packQ v 0) = mulQ (packQ v 0) q⁻¹.1 := by
    rw [val_inv]
    simp only [mulQ, conjQ, imQ_packQ, reQ_packQ, zero_smul, add_zero, zero_add,
      zero_mul, mul_zero]
    rw [dotProduct_neg, dotProduct_comm v, ho, neg_zero, cross3_neg, ← cross3_swap]
  rw [adj, he, mulQ_assoc, _root_.mul_inv_rev, val_mul]

lemma expJac_ortho {x v : V 3} (ho : dir x ⬝ᵥ v = 0) :
    expJac x *ᵥ v = Real.sinc (rad x) • rotate (exp ((1/2:ℝ) • x)) *ᵥ v := by
  by_cases hx : x = 0
  · rw [hx, expJac_zero, rad_zero, Real.sinc_zero, smul_zero, exp_zero, rotate_one, one_smul]
  have hxv : x ⬝ᵥ v = 0 := by
    rw [← rad_smul_dir x, smul_dotProduct, ho, smul_zero]
  have hv : xyz (exp ((1/2:ℝ) • x)) ⬝ᵥ v = 0 := by
    rw [xyz_exp, smul_dotProduct, smul_dotProduct, hxv, smul_zero, smul_zero]
  rw [rotate_mulVec, adj_ortho _ hv, ← exp_add_smul, add_halves, one_smul, expJac,
    ← mulVec_mulVec, coframe_jac (cd_exp x), mderiv_flat, fderiv_exp_ortho hx ho,
    smul_mulQ, imQ_smul]

lemma expJac_factor :
    expJac x = rotate (exp ((1/2:ℝ) • x)) * stretch x (Real.sinc (rad x)) := by
  have ortho (v : V 3) (ho : dir x ⬝ᵥ v = 0) :
      expJac x *ᵥ v = (rotate (exp ((1/2:ℝ) • x)) * stretch x (Real.sinc (rad x))) *ᵥ v := by
    rw [← mulVec_mulVec, stretch_mulVec, ho, zero_smul, smul_zero, add_zero, mulVec_smul,
      expJac_ortho ho]
  have split (v : V 3) : dir x ⬝ᵥ (v - (dir x ⬝ᵥ v) • dir x) = 0 := by
    by_cases hx : x = 0
    · rw [hx, dir_zero, zero_dotProduct]
    rw [dotProduct_sub, dotProduct_smul, rad_eq_one.mp (rad_dir hx), smul_eq_mul,
      mul_one, sub_self]
  apply ext_of_mulVec_single
  intro i
  have h := ortho _ (split (Pi.single i 1))
  simp only [mulVec_sub, mulVec_smul, expJac_dir] at h
  have hj :
      (rotate (exp ((1/2:ℝ) • x)) * stretch x (Real.sinc (rad x))) *ᵥ dir x = dir x := by
    rw [← mulVec_mulVec, stretch_dir, rotate_exp_dir]
  rwa [hj, sub_left_inj] at h

lemma expJac_det : (expJac x).det = Real.sinc (rad x) ^ 2 := by
  by_cases hx : x = 0
  · rw [hx, expJac_zero, det_one, rad_zero, Real.sinc_zero, one_pow]
  rw [expJac_factor, det_mul, rotate_det, one_mul, stretch_det _ hx]

lemma expJac_gram : (expJac x)ᵀ * expJac x = stretch x (Real.sinc (rad x) ^ 2) := by
  rw [expJac_factor, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (rotate _),
    rotate_transpose_mul, Matrix.one_mul, stretch_transpose, pow_two, stretch_mul]

lemma expJac_transpose_dir : (expJac x)ᵀ *ᵥ dir x = dir x :=
  calc
    _ = (expJac x)ᵀ *ᵥ expJac x *ᵥ dir x := by rw [expJac_dir]
    _ = _ := by rw [mulVec_mulVec, expJac_gram, stretch_dir]

lemma logJac_dir {q : S3} (hq : chi q < π) :
    logJac q *ᵥ dir (log q) = dir (log q) := by
  conv => lhs; rhs; rw [← expJac_dir (log q)]
  rw [mulVec_mulVec, logJac_expJac hq, one_mulVec]

lemma logJac_transpose_dir {q : S3} (hq : chi q < π) :
    (logJac q)ᵀ *ᵥ dir (log q) = dir (log q) := by
  conv => lhs; rhs; rw [← expJac_transpose_dir (log q)]
  rw [mulVec_mulVec, ← transpose_mul, mul_eq_one_comm.mp (logJac_expJac hq), transpose_one,
    one_mulVec]

/-! ### Distance from pole -/

variable {q : S3}

lemma chi_eq_rad_log (hq : chi q < π) :
    chi =ᶠ[𝓝 q] rad ∘ log := by
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hq)] with p hp
  exact (rad_log hp).symm

lemma log_ne_zero (hq : chi q ∈ Ioo 0 π) : log q ≠ 0 := by
  rw [Ne, ← rad_eq_zero.not, rad_log hq.2]; exact hq.1.ne'

lemma cmAt_chi (hq : chi q ∈ Ioo 0 π) : CmAt S3 k chi q :=
  ((cmAt_flat_iff.mpr (contDiffAt_rad (log_ne_zero hq))).comp q
    (cdAt_log hq.2)).congr_of_eventuallyEq (chi_eq_rad_log hq.2)

lemma dir_log (hq : chi q < π) : dir (log q) = dir (xyz q) :=
  dir_smul (inv_pos.mpr (sinc_pos (chi_nonneg q) hq)) _

end S3

open S3 in
lemma Qderiv_chi {q : S3} (hq : chi q ∈ Ioo 0 π) (i : Fin 3) :
    Qderiv i chi q = dir (log q) i := by
  rw [Qderiv, frD_congr _ i (chi_eq_rad_log hq.2), frD, mderiv_comp q
    (cmAt_flat_iff.mpr (contDiffAt_rad (log_ne_zero hq))) (cdAt_log hq.2),
    mderiv_flat, fderiv_rad (log_ne_zero hq), mulVec_col, ← logJac]
  have h := congrFun (logJac_transpose_dir hq.2) i
  rw [dotProduct_comm]
  exact h

/-! ### Cylinder -/

namespace ESU

lemma jac_of_space {x : V 4} {p : V 3 → S3} (hp : CdAt (flat 3) S3 1 p (space x)) :
    jac (flat 4) ESU (fun x => (x 0, p (space x))) x =
    spatialBlock (jac (flat 3) S3 p (space x)) := by
  let t := (line.chart (0:ℝ)).symm
  let v := (vprod 1 3).symm x
  have ht : CdAt (flat 1) line 1 t v.1 := (reg_line.isChart _).symm_cdAt trivial
  have hv : v.2 = space x := congrArg Prod.snd (vprod13_symm x)
  have hp' : CdAt (flat 3) S3 1 p v.2 := hv.symm ▸ hp
  have j : jac (flat 1) line t v.1 = 1 := by
    have he : line.chart (t v.1) (t v.1) = v.1 := (line.chart (0:ℝ)).right_inv trivial
    have hh := jac_chart_symm (M := line) (x := t v.1)
    rw [he] at hh
    exact hh
  have he : (fun x : V 4 => (x 0, p (space x))) = Prod.map t p ∘ (vprod 1 3).symm := by
    funext y
    rw [Function.comp_apply, vprod13_symm]
    rfl
  have htp : CdAt (flat 1 ×ᵐ flat 3) (line ×ᵐ S3) 1 (Prod.map t p) v := ht.prodMap _ hp'
  have h := jac_comp (M := flat (1+3)) (N := flat 1 ×ᵐ flat 3) x (f := (vprod 1 3).symm)
    htp cd_vprod_symm.cdAt
  rw [jac_vprod_symm, Matrix.mul_one, jac_prodMap (M := flat 1) (N := flat 3) v ht hp',
    j, hv, ← spatialBlock_eq] at h
  rw [he]
  exact h

def expJac (x : V 4) : Mat 4 4 :=
  coframe (exp x) * jac (flat 4) ESU exp x

def logJac (p : ESU) : Mat 4 4 :=
  jac ESU (flat 4) log p * frame p

lemma contDiff_expJac : ContDiff ℝ k expJac :=
  contDiff_iff_contDiffAt.mpr fun x => cmAt_flat_iff.mp ((cd_exp x).co_mat isDFrame le_rfl)

lemma cmAt_logJac {p : ESU} (hp : chi p < π) :
    CmAt ESU k logJac p := (cdAt_log hp).fr_mat isDFrame le_rfl

lemma jac_exp (x : V 4) : jac (flat 4) ESU exp x = frame (exp x) * expJac x := by
  rw [expJac, ← Matrix.mul_assoc, frame_mul_coframe, Matrix.one_mul]

lemma jac_log (p : ESU) : jac ESU (flat 4) log p = logJac p * coframe p := by
  rw [logJac, Matrix.mul_assoc, frame_mul_coframe, Matrix.mul_one]

lemma logJac_expJac {p : ESU} (hp : chi p < π) :
    logJac p * expJac (log p) = 1 := by
  rw [logJac, expJac, exp_log hp, Matrix.mul_assoc, ← Matrix.mul_assoc (frame _),
    frame_mul_coframe, Matrix.one_mul]
  exact isChart_log.jac_right_inv hp

lemma space_log (p : ESU) : space (log p) = S3.log p.2 := space_vecT ..

lemma expJac_eq (x : V 4) :
    expJac x = spatialBlock (S3.expJac (space x)) := by
  unfold expJac coframe exp
  rw [jac_of_space (S3.cd_exp (space x)), ← spatialBlock_mul]
  rfl

lemma logJac_eq {p : ESU} (hp : chi p < π) :
    logJac p = spatialBlock (S3.logJac p.2) := by
  apply left_inv_eq_right_inv (logJac_expJac hp)
  rw [expJac_eq, space_log, ← spatialBlock_mul,
    mul_eq_one_comm.mp (S3.logJac_expJac (q := p.2) hp), spatialBlock_one]

lemma expJac_det (x : V 4) :
    (expJac x).det = Real.sinc (rad (space x)) ^ 2 := by
  rw [expJac_eq, spatialBlock_det, S3.expJac_det]

lemma expJac_center {x : V 4} (hx : space x = 0) : expJac x = 1 := by
  rw [expJac_eq, hx, S3.expJac_zero, spatialBlock_one]

lemma expJac_gram (x : V 4) :
    (expJac x)ᵀ * expJac x =
      spatialBlock (S3.stretch (space x) (Real.sinc (rad (space x)) ^ 2)) := by
  rw [expJac_eq, ← spatialBlock_transpose, ← spatialBlock_mul, S3.expJac_gram]

lemma expJac_time (x : V 4) (t : ℝ) :
    expJac x *ᵥ vecT t 0 = vecT t 0 := by
  rw [expJac_eq, spatialBlock_mulVec_vecT, mulVec_zero]

lemma expJac_dir (x : V 4) (t : ℝ) :
    expJac x *ᵥ vecT t (dir (space x)) = vecT t (dir (space x)) := by
  rw [expJac_eq, spatialBlock_mulVec_vecT,
    S3.expJac_dir]

lemma expJac_transpose_time (x : V 4) (t : ℝ) :
    (expJac x)ᵀ *ᵥ vecT t 0 = vecT t 0 := by
  rw [expJac_eq, ← spatialBlock_transpose, spatialBlock_mulVec_vecT, mulVec_zero]

lemma expJac_transpose_dir (x : V 4) (t : ℝ) :
    (expJac x)ᵀ *ᵥ vecT t (dir (space x)) = vecT t (dir (space x)) := by
  rw [expJac_eq, ← spatialBlock_transpose, spatialBlock_mulVec_vecT,
    S3.expJac_transpose_dir]

lemma logJac_time {p : ESU} (hp : chi p < π) (t : ℝ) :
    logJac p *ᵥ vecT t 0 = vecT t 0 := by
  rw [logJac_eq hp, spatialBlock_mulVec_vecT, mulVec_zero]

lemma logJac_dir {p : ESU} (hp : chi p < π) (t : ℝ) :
    logJac p *ᵥ vecT t (dir (space (log p))) = vecT t (dir (space (log p))) := by
  rw [logJac_eq hp, spatialBlock_mulVec_vecT,
    space_log, S3.logJac_dir (q := p.2) hp]

lemma logJac_transpose_time {p : ESU} (hp : chi p < π) (t : ℝ) :
    (logJac p)ᵀ *ᵥ vecT t 0 = vecT t 0 := by
  rw [logJac_eq hp, ← spatialBlock_transpose, spatialBlock_mulVec_vecT, mulVec_zero]

lemma logJac_transpose_dir {p : ESU} (hp : chi p < π) (t : ℝ) :
    (logJac p)ᵀ *ᵥ vecT t (dir (space (log p))) = vecT t (dir (space (log p))) := by
  rw [logJac_eq hp, ← spatialBlock_transpose, spatialBlock_mulVec_vecT,
    space_log, S3.logJac_transpose_dir (q := p.2) hp]

lemma cmAt_chi {p : ESU} (hp : chi p ∈ Ioo 0 π) : CmAt ESU k chi p :=
  (S3.cmAt_chi (q := p.2) hp).comp p (cd_snd S3.reg p)

end ESU

open ESU in
lemma Ederiv_chi {p : ESU} (hp : chi p ∈ Ioo 0 π) (i : Fin 4) :
    Ederiv i chi p = vecT 0 (dir (space (log p))) i := by
  rcases p with ⟨t,q⟩
  induction i using Fin.cases with
  | zero =>
    rw [Ederiv_time (cmAt_chi hp), vecT_zero]
    exact deriv_const t (S3.chi q)
  | succ i =>
    rw [Ederiv_space (cmAt_chi hp), space_log, vecT_succ]
    exact Qderiv_chi (q := q) hp i

/-! ### Metric in frame -/

open S3 in
lemma S3.coframe_gram (q : S3) :
    (coframe q)ᵀ * coframe q = sph.round q := by
  have h : sph.frame q = basisMat q * coframe q := by
    rw [← sph_frame_mul, Matrix.mul_assoc, frame_mul_coframe, Matrix.mul_one]
  rw [sph.round, h, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (basisMat q), transpose_basis, Matrix.one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
