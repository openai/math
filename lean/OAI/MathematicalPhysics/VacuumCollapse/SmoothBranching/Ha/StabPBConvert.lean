module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Changing chamber variables

We package pointwise smoothness and inversion of the change of dependent
variable `pass` (shrinking to expanding). Also pointwise compatibility
of the local equations (`ConvertAPI`) including off-shell conversion
of residuals. Cf. Ha, Af1.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter EAlg World _root_.Matrix EAlg.Reduced
open scoped Topology _root_.ContDiff

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

variable {z y : V 4} {q : G}

/-- Transformation on residuals. -/
def passMat (z : V 4) (q : G) : Mat 10 10 :=
  residMap (jacmat switch z) q (pass z q)

def switchBack (z : V 4) (q : G) : Mat 4 4 :=
  let J := jacmat switch z
  Real.exp (2 * radClock (sp z)) • (Jᵀ * decode q * J)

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

lemma same_jac (h : sp z = sp y) : jacmat switch z = jacmat switch y := by
  ext
  simp only [jacmat_apply, pd, fderiv_switch_eq h]

lemma sq_jac (z : V 4) : jacmat switch z * jacmat switch z = 1 := by
  have h := contDiff_switch.differentiable (by decide)
  have e := jacmat_comp (h (switch z)) (h z)
  rwa [show switch ∘ switch = id from funext switch_switch, jacmat_id,
    same_jac (sp_switch z), eq_comm] at e

lemma det_jac (z : V 4) : (jacmat switch z).det ≠ 0 := by
  intro h
  apply zero_ne_one' ℝ
  rw [← det_one (R := ℝ) (n := Fin 4), ← sq_jac z, det_mul, h, zero_mul]

lemma cd_jac : ContDiff ℝ ∞ (jacmat switch) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiff_switch.contDiffAt.jacmat (by simp)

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

private theorem cd_matrix (c : ℝ) : ContDiff ℝ ∞ (fun p : Z =>
    let J := jacmat switch p.1
    Real.exp (c * radClock (sp p.1)) • (Jᵀ * decode p.2 * J)) := by
  have hj : ContDiff ℝ ∞ (fun p : Z => jacmat switch p.1) := cd_jac.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun p : Z => decode p.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => decode_cd contDiffAt_snd
  exact (contDiff_const.mul (contDiff_radClock.comp
    (contDiff_sp.comp contDiff_fst))).exp.smul ((hj.matrix_transpose.matrix_mul hd).matrix_mul hj)

private theorem symm_matrix (J : Mat 4 4) (c : ℝ) :
    (c • (Jᵀ * decode q * J)).IsSymm := by
  apply IsSymm.smul
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (decode_sym _).eq, Matrix.mul_assoc]

theorem switchMat_cd : ContDiff ℝ ∞ (fun p : Z => switchMat p.1 p.2) :=
  cd_matrix _

theorem switchBack_cd : ContDiff ℝ ∞ (fun p : Z => switchBack p.1 p.2) :=
  cd_matrix _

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
  encode_cd switchMat_cd.contDiffAt (sliced_entry h.sliced).ne'

theorem RePortal.repass_cd (h : RePortal z q) :
    ContDiffAt ℝ ∞ (fun p : Z => repass p.1 p.2) (z,q) :=
  encode_cd switchBack_cd.contDiffAt (sliced_entry h.sliced).ne'

theorem Portal.passMat_cd (h : Portal z q) :
    ContDiffAt ℝ ∞ (fun p : Z => passMat p.1 p.2) (z,q) :=
  residMap_cd (cd_jac.comp contDiff_fst).contDiffAt contDiffAt_snd h.pass_cd h.good h.good_pass

theorem Portal.passMat_det (h : Portal z q) : (passMat z q).det ≠ 0 :=
  residMap_det (det_jac z) h.good h.good_pass

theorem Portal.eventually (h : Portal z q) : ∀ᶠ p : Z in 𝓝 (z,q), Portal p.1 p.2 := by
  filter_upwards [continuousAt_snd.eventually (isOpen_good.mem_nhds h.good),
    switchMat_cd.continuous.continuousAt.eventually h.sliced.eventually_symm] with p hp hm
  exact ⟨hp, hm (symm_matrix _ _)⟩

theorem RePortal.eventually (h : RePortal z q) : ∀ᶠ p : Z in 𝓝 (z,q), RePortal p.1 p.2 := by
  filter_upwards [continuousAt_snd.eventually (isOpen_good.mem_nhds h.good),
    switchBack_cd.continuous.continuousAt.eventually h.sliced.eventually_symm] with p hp hm
  exact ⟨hp, hm (symm_matrix _ _)⟩

/-! ## Inversion -/

private theorem cancel_matrix (z : V 4) (m : Mat 4 4) (a b : ℝ) (h : a + b = 0) :
    let J := jacmat switch z
    Real.exp a • (Jᵀ * (Real.exp b • (Jᵀ * m * J)) * J) = m := by
  let J := jacmat switch z
  have hj : J * J = 1 := sq_jac z
  dsimp only
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Real.exp_add, h, Real.exp_zero, one_smul,
    Matrix.mul_assoc, Matrix.mul_assoc _ J J, hj, mul_one, ← Matrix.mul_assoc,
    ← transpose_mul, hj, transpose_one, one_mul]

theorem Portal.switchBack_pass (h : Portal z q) :
    switchBack z (pass z q) = decode q := by
  rw [switchBack, h.decode_pass]
  apply cancel_matrix
  rw [neg_mul, add_neg_cancel]

theorem RePortal.switchMat_repass (h : RePortal z q) :
    switchMat z (repass z q) = decode q := by
  rw [switchMat, h.decode_repass]
  apply cancel_matrix
  rw [neg_mul, neg_add_cancel]

theorem Portal.repass_pass (h : Portal z q) : repass z (pass z q) = q := by
  rw [repass, h.switchBack_pass, encode_decode]

theorem RePortal.pass_repass (h : RePortal z q) : pass z (repass z q) = q := by
  rw [pass, h.switchMat_repass, encode_decode]

theorem Portal.rePortal_pass (h : Portal z q) : RePortal z (pass z q) :=
  ⟨h.good_pass, by rw [h.switchBack_pass, sliced_decode]; exact h.good⟩

theorem RePortal.portal_repass (h : RePortal z q) : Portal z (repass z q) :=
  ⟨h.good_repass, by rw [h.switchMat_repass, sliced_decode]; exact h.good⟩

/-! ## The equation in either chart

Compatibility of local settings here is germ compatibility; no radius
restriction is needed. -/

class ConvertAPI : Prop where
  pass_resid {i e : Setup} {z} {u : Ground G}
      (h : Portal z (u.uncurry (switch z)))
      (hu : ContDiffAt ℝ 3 u.uncurry (switch z))
      (hi : ContDiffAt ℝ 2 i.localS.uncurry (switch z))
      (he : ∀ᶠ y in 𝓝 z, e.localS.uncurry y = pullS (jacmat switch y)
        (WJ.hess switch y) (i.localS.uncurry (switch y))) :
    form.resid ((e.expand 0).envBase.uncurry z, (across u).j2.uncurry z) =
      passMat z (u.uncurry (switch z)) *ᵥ
        form.resid (i.shrink.envBase.uncurry (switch z), u.j2.uncurry (switch z))
  pass_lin {i e : Setup} {z} {u : Ground G}
      (h : Portal z (u.uncurry (switch z)))
      (hu : ContDiffAt ℝ 3 u.uncurry (switch z))
      (hi : ContDiffAt ℝ 2 i.localS.uncurry (switch z))
      (he : ∀ᶠ y in 𝓝 z, e.localS.uncurry y = pullS (jacmat switch y)
        (WJ.hess switch y) (i.localS.uncurry (switch y)))
      {du : Ground G} (hdu : ContDiffAt ℝ 3 du.uncurry (switch z))
      (hf : form.resid (i.shrink.envBase.uncurry (switch z), u.j2.uncurry (switch z)) = 0) :
    (form.lin ((e.expand 0).envBase.uncurry z, (across u).j2.uncurry z)).resid
        ((dAcross u du).j2.uncurry z) =
      passMat z (u.uncurry (switch z)) *ᵥ
        (form.lin (i.shrink.envBase.uncurry (switch z), u.j2.uncurry (switch z))).resid
          (du.j2.uncurry (switch z))

namespace Portal
export ConvertAPI (pass_resid pass_lin)
end Portal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
