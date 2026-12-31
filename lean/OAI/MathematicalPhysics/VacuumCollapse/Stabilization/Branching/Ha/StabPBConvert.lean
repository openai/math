module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Changing chamber variables

We package pointwise smoothness and inversion of the change of dependent
variable `pass` (shrinking to expanding). Also pointwise compatibility
of the local equations (`ConvertAPI`) including off-shell conversion
of residuals. Cf. Ha, Af1.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching

open _root_.Filter Branching.EAlg SmoothBranching.EAlg SmoothBranching.World _root_.Matrix EAlg.Reduced
open scoped Topology _root_.ContDiff

open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

variable {z y : V 4} {q : G}

/-- Transformation on residuals. -/
def passMat (z : V 4) (q : G) : Mat 10 10 :=
  residMap (jacmat switchF z) q (pass z q)

def switchBack (z : V 4) (q : G) : Mat 4 4 :=
  let J := (jacmat switchF z)⁻¹
  Real.exp (2 * radClockF (sp z)) • (Jᵀ * decode q * J)

/-- Change of dependent variable from expanding to shrinking. -/
def repass (z : V 4) (q : G) : G :=
  encode (switchBack z q)

structure Portal (z : V 4) (q : G) : Prop where
  good : Good q
  sliced : Sliced (switchMat z q)

structure RePortal (z : V 4) (q : G) : Prop where
  good : Good q
  sliced : Sliced (switchBack z q)

/-! ## Switch Jacobian -/

lemma same_jac (h : sp z = sp y) : jacmat switchF z = jacmat switchF y := by
  ext
  simp only [jacmat_apply, pd, fderiv_switchF_eq h]

private lemma det_of_sliced {J m : Mat 4 4} {c : ℝ} (h : Sliced (c • (Jᵀ * m * J))) :
    J.det ≠ 0 := by
  intro he
  apply h.det_ne
  rw [det_smul, det_mul, he, mul_zero, mul_zero]

lemma Portal.det_jac (h : Portal z q) : (jacmat switchF z).det ≠ 0 :=
  det_of_sliced h.sliced

lemma RePortal.det_jac (h : RePortal z q) : (jacmat switchF z).det ≠ 0 := by
  simpa using det_of_sliced h.sliced

lemma cd_jac : ContDiff ℝ ∞ (jacmat switchF) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiff_switchF.contDiffAt.jacmat (by simp)

/-! ## Independence of time -/

lemma switchMat_congr (h : sp z = sp y) : switchMat z = switchMat y := by
  unfold switchMat
  rw [same_jac h, h]

lemma switchBack_congr (h : sp z = sp y) : switchBack z = switchBack y := by
  unfold switchBack
  rw [same_jac h, h]

lemma pass_congr (h : sp z = sp y) : pass z = pass y := by
  unfold pass
  rw [switchMat_congr h]

lemma repass_congr (h : sp z = sp y) : repass z = repass y := by
  unfold repass
  rw [switchBack_congr h]

lemma passMat_congr (h : sp z = sp y) : passMat z = passMat y := by
  unfold passMat
  rw [pass_congr h, same_jac h]

/-! ## Regularity -/

local notation "Z" => V 4 × G

private theorem cd_matrix {J : Z → Mat 4 4} {x : Z}
    (hj : ContDiffAt ℝ ∞ J x) (c : ℝ) :
    ContDiffAt ℝ ∞ (fun p : Z =>
      Real.exp (c * radClockF (sp p.1)) • ((J p)ᵀ * decode p.2 * J p)) x :=
  (contDiff_const.mul (contDiff_radClockF.comp
    (contDiff_sp.comp contDiff_fst))).exp.contDiffAt.smul
    ((hj.matrix_transpose.matrix_mul (decode_cd contDiffAt_snd)).matrix_mul hj)

private theorem symm_matrix (J : Mat 4 4) (c : ℝ) :
    (c • (Jᵀ * decode q * J)).IsSymm := by
  apply IsSymm.smul
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (decode_sym _).eq, Matrix.mul_assoc]

theorem switchMat_cd : ContDiff ℝ ∞ (fun p : Z => switchMat p.1 p.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_matrix (cd_jac.comp contDiff_fst).contDiffAt _

theorem RePortal.switchBack_cd (h : RePortal z q) :
    ContDiffAt ℝ ∞ (fun p : Z => switchBack p.1 p.2) (z,q) := by
  have h₁ : ContDiffAt ℝ ∞ (fun p : Z => jacmat switchF p.1) (z,q) :=
    (cd_jac.comp contDiff_fst).contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun p : Z => (jacmat switchF p.1)⁻¹) (z,q) :=
    h₁.matrix_inv h.det_jac
  exact cd_matrix h₂ _

theorem Portal.decode_pass (h : Portal z q) : decode (pass z q) = switchMat z q :=
  decode_encode_sliced h.sliced

theorem Portal.good_pass (h : Portal z q) : Good (pass z q) :=
  good_encode h.sliced

theorem RePortal.decode_repass (h : RePortal z q) : decode (repass z q) = switchBack z q :=
  decode_encode_sliced h.sliced

theorem RePortal.good_repass (h : RePortal z q) : Good (repass z q) :=
  good_encode h.sliced

theorem Portal.pass_cd (h : Portal z q) :
    ContDiffAt ℝ ∞ (fun p : Z => pass p.1 p.2) (z,q) :=
  encode_cd switchMat_cd.contDiffAt h.sliced

theorem RePortal.repass_cd (h : RePortal z q) :
    ContDiffAt ℝ ∞ (fun p : Z => repass p.1 p.2) (z,q) :=
  encode_cd h.switchBack_cd h.sliced

theorem Portal.passMat_cd (h : Portal z q) :
    ContDiffAt ℝ ∞ (fun p : Z => passMat p.1 p.2) (z,q) :=
  residMap_cd (cd_jac.comp contDiff_fst).contDiffAt contDiffAt_snd h.pass_cd h.good h.good_pass

theorem Portal.passMat_det (h : Portal z q) : (passMat z q).det ≠ 0 :=
  residMap_det h.det_jac h.good h.good_pass

theorem Portal.eventually (h : Portal z q) : ∀ᶠ p : Z in 𝓝 (z,q), Portal p.1 p.2 := by
  filter_upwards [continuousAt_snd.eventually (isOpen_good.mem_nhds h.good),
    switchMat_cd.continuous.continuousAt.eventually h.sliced.eventually_symm] with p hp hm
  exact ⟨hp, hm (symm_matrix _ _)⟩

theorem RePortal.eventually (h : RePortal z q) : ∀ᶠ p : Z in 𝓝 (z,q), RePortal p.1 p.2 := by
  filter_upwards [continuousAt_snd.eventually (isOpen_good.mem_nhds h.good),
    h.switchBack_cd.continuousAt.eventually h.sliced.eventually_symm] with p hp hm
  exact ⟨hp, hm (symm_matrix _ _)⟩

/-! ## Inversion -/

private theorem cancel_matrix {J K m : Mat 4 4} (hj : J * K = 1)
    {a b : ℝ} (h : a + b = 0) :
    Real.exp a • (Kᵀ * (Real.exp b • (Jᵀ * m * J)) * K) = m := by
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Real.exp_add, h, Real.exp_zero, one_smul,
    Matrix.mul_assoc, Matrix.mul_assoc _ J K, hj, mul_one, ← Matrix.mul_assoc,
    ← transpose_mul, hj, transpose_one, one_mul]

theorem Portal.switchBack_pass (h : Portal z q) :
    switchBack z (pass z q) = decode q := by
  rw [switchBack, h.decode_pass]
  apply cancel_matrix (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_jac))
  rw [neg_mul, add_neg_cancel]

theorem RePortal.switchMat_repass (h : RePortal z q) :
    switchMat z (repass z q) = decode q := by
  rw [switchMat, h.decode_repass]
  apply cancel_matrix (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_jac))
  rw [neg_mul, neg_add_cancel]

theorem Portal.repass_pass (h : Portal z q) : repass z (pass z q) = q := by
  rw [repass, h.switchBack_pass, encode_decode h.good]

theorem RePortal.pass_repass (h : RePortal z q) : pass z (repass z q) = q := by
  rw [pass, h.switchMat_repass, encode_decode h.good]

theorem Portal.rePortal_pass (h : Portal z q) : RePortal z (pass z q) :=
  ⟨h.good_pass, by rw [h.switchBack_pass, sliced_decode]; exact h.good⟩

theorem RePortal.portal_repass (h : RePortal z q) : Portal z (repass z q) :=
  ⟨h.good_repass, by rw [h.switchMat_repass, sliced_decode]; exact h.good⟩

/-! ## The equation in either chart

Compatibility of local settings here is germ compatibility; no radius
restriction is needed. -/

class ConvertAPI : Prop where
  pass_resid {i e : Setup} {z} {u : Ground G}
      (h : Portal z (u.uncurry (switchF z)))
      (hu : ContDiffAt ℝ 3 u.uncurry (switchF z))
      (hi : ContDiffAt ℝ 2 i.localS.uncurry (switchF z))
      (he : ∀ᶠ y in 𝓝 z, e.localS.uncurry y = pullS (jacmat switchF y)
        (WJ.hess switchF y) (i.localS.uncurry (switchF y))) :
    form.resid ((e.expand 0).envBase.uncurry z, (across u).j2.uncurry z) =
      passMat z (u.uncurry (switchF z)) *ᵥ
        form.resid (i.shrink.envBase.uncurry (switchF z), u.j2.uncurry (switchF z))
  pass_lin {i e : Setup} {z} {u : Ground G}
      (h : Portal z (u.uncurry (switchF z)))
      (hu : ContDiffAt ℝ 3 u.uncurry (switchF z))
      (hi : ContDiffAt ℝ 2 i.localS.uncurry (switchF z))
      (he : ∀ᶠ y in 𝓝 z, e.localS.uncurry y = pullS (jacmat switchF y)
        (WJ.hess switchF y) (i.localS.uncurry (switchF y)))
      {du : Ground G} (hdu : ContDiffAt ℝ 3 du.uncurry (switchF z))
      (hf : form.resid (i.shrink.envBase.uncurry (switchF z), u.j2.uncurry (switchF z)) = 0) :
    (form.lin ((e.expand 0).envBase.uncurry z, (across u).j2.uncurry z)).resid
        ((dAcross u du).j2.uncurry z) =
      passMat z (u.uncurry (switchF z)) *ᵥ
        (form.lin (i.shrink.envBase.uncurry (switchF z), u.j2.uncurry (switchF z))).resid
          (du.j2.uncurry (switchF z))

namespace Portal

export ConvertAPI (pass_resid pass_lin)
end Portal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
