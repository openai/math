module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastSoftGeoRecipe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Coordinates and regularity of the canonical lift

Identification of disk and Cartesian polar coordinates, and translation
to frame components and derivatives. Proof of `Atlas`.

Given vanishing conditions at the wall, the lift has controlled regularity
even through the wall. Off the wall the vanishing conditions are vacuous.
Later we will verify them for metrics with admissible defects.

Also: the lift is local and respects clock translation; at empty background
it gives the zero phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

local notation "MM" => Mat 4 4

namespace Skin
open _root_.Matrix

/-! ## Charts -/

variable (s : Skin) {p : ESU} {x : V 4} {k : ℕ∞ω}

lemma chart_source : s.chart.source = {p | ESU.z p ≠ -1} := by
  ext p
  rw [mem_ofPred_eq, ne_comm, Ne, neg_eq_iff_add_eq_zero, ← Ne, ← ESU.mem_stereo]
  cases s
  · rfl
  · exact ESU.mem_stereo_chi.symm

lemma chart_target : s.chart.target = s.dom := by
  cases s
  · exact ESU.stereo_target
  · rfl

lemma isOpen_dom : IsOpen s.dom := s.chart_target ▸ s.chart.open_target

lemma isChart : IsChart ESU k s.chart := by
  cases s
  · exact ESU.isChart_stereo
  · exact ESU.isChart_log

lemma cd_showP : Cd (flat 4) ESU k s.showP := by
  cases s
  · exact ESU.cd_stereo_symm
  · exact ESU.cd_exp

lemma z_showP (x : V 4) : ESU.z (s.showP x) = s.z x := by
  cases s
  · exact ESU.z_stereo_symm _
  · change ESU.z (ESU.exp _) = Canvas.factor _ _
    rw [ESU.z_exp, Canvas.factor, one_mul]

lemma fst_showP (x : V 4) : (s.showP x).1 = x 0 := by
  cases s
  · exact congrArg Prod.fst (ESU.stereo_symm _)
  · rfl

lemma showP_space (y : V 4) (h : sp x = sp y) :
    (s.showP x).2 = (s.showP y).2 := by
  cases s
  · change (ESU.stereo.symm x).2 = (ESU.stereo.symm y).2
    rw [ESU.stereo_symm, ESU.stereo_symm]
    exact congrArg (sph.stereo true).symm h
  · exact congrArg S3.exp h

lemma contDiff_z : ContDiff ℝ k s.z := by
  have e : s.z = ESU.z ∘ s.showP := funext fun _ => (s.z_showP _).symm
  rw [e]
  exact cm_flat_iff.mp (ESU.cm_z.comp s.cd_showP)

lemma cdAt_back (hp : ESU.z p ≠ -1) : CdAt ESU (flat 4) k s.back p :=
  s.isChart.cdAt (by rwa [s.chart_source])

lemma back_showP (hx : x ∈ s.dom) : s.back (s.showP x) = x :=
  s.chart.right_inv (by rwa [s.chart_target])

lemma showP_back (hp : ESU.z p ≠ -1) : s.showP (s.back p) = p :=
  s.chart.left_inv (by rwa [s.chart_source])

lemma showP_off (hx : x ∈ s.dom) : ESU.z (s.showP x) ≠ -1 := by
  change s.chart.symm x ∈ {p | ESU.z p ≠ -1}
  rw [← s.chart_source]
  exact s.chart.map_target (by rwa [s.chart_target])

lemma back_mem (hp : ESU.z p ≠ -1) : s.back p ∈ s.dom := by
  rw [← s.chart_target]
  exact s.chart.map_source (by rwa [s.chart_source])

/-! ## Jacobian into the frame -/

/-- Same as `jac` on the chart, but defined even beyond. -/
def fullJac (x : V 4) : MM :=
  ESU.coframe (s.showP x) * SmoothBranching.jac (flat 4) ESU s.showP x

lemma contDiff_fullJac : ContDiff ℝ k s.fullJac := by
  have e : s.fullJac = frJac (flat 4) ESU (fun _ => 1) ESU.coframe s.showP := by
    funext x
    rw [frJac, Matrix.mul_one]
    rfl
  rw [e]
  exact cm_flat_iff.mp (s.cd_showP.frJac (isDFrame_flat 4) ESU.isDFrame le_rfl)

lemma cmAt_toCoord (hp : ESU.z p ≠ -1) : CmAt ESU k s.toCoord p := by
  have e : s.toCoord = frJac ESU (flat 4) ESU.frame (fun _ => 1) s.back := by
    funext p
    rw [frJac, Matrix.one_mul]
    rfl
  rw [e]
  exact (s.cdAt_back hp).frJac ESU.isDFrame (isDFrame_flat 4) le_rfl

lemma nhds_dom (hx : x ∈ s.dom) : ∀ᶠ y in 𝓝 x, y ∈ s.dom :=
  s.isOpen_dom.mem_nhds hx

lemma toCoord_mul_fullJac (hx : x ∈ s.dom) : s.toCoord (s.showP x) * s.fullJac x = 1 := by
  rw [toCoord, fullJac, Matrix.mul_assoc, ← Matrix.mul_assoc (ESU.frame _),
    ESU.frame_mul_coframe, Matrix.one_mul]
  exact jac_left_inv (s.cd_showP x) (s.cdAt_back (s.showP_off hx))
    ((s.nhds_dom hx).mono fun _ => s.back_showP)

lemma jac_full (hx : x ∈ s.dom) : s.jac x = s.fullJac x :=
  inv_eq_right_inv (s.toCoord_mul_fullJac hx)

lemma contDiffAt_jac (hx : x ∈ s.dom) : ContDiffAt ℝ k s.jac x :=
  s.contDiff_fullJac.contDiffAt.congr_of_eventuallyEq
    ((s.nhds_dom hx).mono fun _ => s.jac_full)

lemma toCoord_mul_jac (hx : x ∈ s.dom) : s.toCoord (s.showP x) * s.jac x = 1 :=
  (s.jac_full hx).symm ▸ s.toCoord_mul_fullJac hx

lemma jac_mul_toCoord (hx : x ∈ s.dom) : s.jac x * s.toCoord (s.showP x) = 1 :=
  mul_eq_one_comm.mp (s.toCoord_mul_jac hx)

private lemma det_ne {A B : MM} (h : A * B = 1) : A.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← Matrix.det_mul A B, h, Matrix.det_one]; exact one_ne_zero)

lemma det_jac (hx : x ∈ s.dom) : (s.jac x).det ≠ 0 :=
  det_ne (s.jac_mul_toCoord hx)

/-! ## Inversion -/

lemma sp_twist (x : V 4) : sp (twist x) = -sp x := sp_tx ..

lemma twist_twist (x : V 4) : twist (twist x) = x := by
  rw [twist, sp_twist, neg_neg, twist, tx_zero, tx_sp]

lemma twist_eq : twist = (matCL 4 4 (-eta 4) : V 4 → V 4) := by
  funext x i
  change twist x i = (-eta 4 *ᵥ x) i
  rw [neg_mulVec, Pi.neg_apply, eta_mulVec_apply]
  cases i using Fin.cases
  · rw [ite_eq_left rfl, neg_neg, twist, tx_zero]
  · rw [ite_eq_right (Fin.succ_ne_zero _), twist, tx_succ]
    rfl

lemma contDiff_twist : ContDiff ℝ k twist := by
  rw [twist_eq]
  exact ContinuousLinearMap.contDiff _

lemma jacmat_twist (x : V 4) : jacmat twist x = -eta 4 := by
  rw [twist_eq, jacmat_eq_jac, jac_flat, ContinuousLinearMap.fderiv]
  exact (matCL 4 4).symm_apply_apply _

lemma twist_mem_iff : twist x ∈ s.dom ↔ x ∈ s.dom := by
  cases s
  · rfl
  · change rad _ < _ ↔ rad _ < _
    rw [sp_twist, rad_neg]

lemma z_twist (x : V 4) : s.z (twist x) = s.z x := by
  cases s
  · simp only [z, defZ, sp_twist, sph.factor, neg_dotProduct, dotProduct_neg, neg_neg]
  · simp only [z, Canvas.factor, sp_twist, rad_neg]

private lemma xyz_disk (x : V 4) :
    S3.xyz (disk.showP x).2 = sph.factor (sp x) • sp x := by
  change S3.xyz (ESU.stereo.symm x).2 = _
  rw [ESU.stereo_symm]
  exact funext fun _ => sph.param_castSucc ..

lemma showP_twist (x : V 4) :
    s.showP (twist x) = ESU.inversion (s.showP x) := by
  refine Prod.ext ?_ (S3.ext_xyz_z ?_ ?_)
  · change (s.showP _).1 = (s.showP _).1
    rw [fst_showP, fst_showP, twist, tx_zero]
  · change _ = S3.xyz (s.showP x).2⁻¹
    rw [S3.xyz_inv]
    cases s
    · rw [xyz_disk, xyz_disk, sp_twist, sph.factor, neg_dotProduct, dotProduct_neg, neg_neg,
        smul_neg]
      rfl
    · change S3.xyz (S3.exp (sp (twist x))) = - S3.xyz (S3.exp (sp x))
      rw [sp_twist, S3.xyz_exp, S3.xyz_exp, rad_neg, smul_neg]
  · change ESU.z (s.showP _) = ESU.z (ESU.inversion _)
    rw [ESU.z_inversion, z_showP, z_showP, z_twist]

private lemma fullJac_transform {r : V 4 → V 4} (hr : ContDiff ℝ 1 r)
    {R : ESU → ESU} (hR : Cd ESU ESU 1 R)
    (he : s.showP ∘ r = R ∘ s.showP)
    (A : MM) (hA : SmoothBranching.jac ESU ESU R (s.showP x) * ESU.frame (s.showP x) =
      ESU.frame (R (s.showP x)) * A) :
    s.fullJac (r x) * jacmat r x = A * s.fullJac x := by
  have e : s.showP (r x) = R (s.showP x) := congrFun he x
  have ej : SmoothBranching.jac (flat 4) ESU s.showP x = ESU.frame (s.showP x) * s.fullJac x := by
    rw [fullJac, ← Matrix.mul_assoc, ESU.frame_mul_coframe, Matrix.one_mul]
  rw [fullJac, Matrix.mul_assoc, jacmat_eq_jac,
    ← jac_comp (M := flat 4) (f := r) x (s.cd_showP _) (cd_flat_iff.mpr hr x), he,
    jac_comp (f := s.showP) (M := flat 4) x (hR _) (s.cd_showP _), ej,
    ← Matrix.mul_assoc (SmoothBranching.jac ESU ESU _ _), hA, Matrix.mul_assoc, e,
    ← Matrix.mul_assoc, ESU.coframe_mul_frame, Matrix.one_mul]

lemma fullJac_twist (x : V 4) :
    s.fullJac (twist x) * (-eta 4) = ESU.mirrorRot (s.showP x) * s.fullJac x := by
  rw [← jacmat_twist x]
  exact s.fullJac_transform contDiff_twist ESU.cd_inversion
    (funext (s.showP_twist)) _ (ESU.jac_inversion _)

lemma toCoord_twist (hx : x ∈ s.dom) :
    -eta 4 * s.toCoord (s.showP x) =
    s.toCoord (s.showP (twist x)) * ESU.mirrorRot (s.showP x) := by
  have hj := congrArg (fun J => s.toCoord (s.showP (twist x)) * J * s.toCoord (s.showP x))
    (s.fullJac_twist x)
  rwa [← Matrix.mul_assoc, s.toCoord_mul_fullJac (s.twist_mem_iff.mpr hx), Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, ← s.jac_full hx,
    s.jac_mul_toCoord hx, Matrix.mul_one] at hj

lemma mirrorRot_eta (p : ESU) : ESU.mirrorRot p * ESU.eta = ESU.eta * ESU.mirrorRot p := by
  rw [ESU.mirrorRot_eq, Recipe.eta_eq, eta]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact mul_comm ..
  · rw [ESU.spatialBlock_zero_succ, zero_mul, mul_zero]
  · rw [ESU.spatialBlock_succ_zero, zero_mul, mul_zero]
  · simp

lemma pull_eta_mirrorRot (p : ESU) : pull ESU.eta (ESU.mirrorRot p) = ESU.eta := by
  rw [pull, Matrix.mul_assoc, ← mirrorRot_eta, ← Matrix.mul_assoc,
    ESU.mirrorRot_transpose_mul, Matrix.one_mul]

lemma framed_showP (g : V 4 → MM) (hx : x ∈ s.dom) :
    s.framed g (s.showP x) = pull (g x) (s.toCoord (s.showP x)) := by
  rw [framed, s.back_showP hx]

lemma framed_twisted (g : V 4 → MM) (hx : x ∈ s.dom) :
    s.framed (twisted g) (s.showP x) =
    pull (s.framed g (ESU.inversion (s.showP x))) (ESU.mirrorRot (s.showP x)) := by
  rw [s.framed_showP _ hx, twisted, ← pull_mul, s.toCoord_twist hx,
    ← showP_twist, s.framed_showP _ (s.twist_mem_iff.mpr hx), pull_mul]

/-! ## Stationarity -/

lemma sp_shift (x : V 4) (t : ℝ) : sp (x + tx t 0) = sp x := by
  rw [sp_add, sp_tx, add_zero]

lemma mem_shift (t : ℝ) : x + tx t 0 ∈ s.dom ↔ x ∈ s.dom := by
  cases s
  · rfl
  · change rad _ < _ ↔ rad _ < _
    rw [sp_shift]

lemma showP_shift (x : V 4) (t : ℝ) :
    s.showP (x + tx t 0) = ESU.shift t (s.showP x) := by
  refine Prod.ext ?_ (s.showP_space x (sp_shift _ _))
  change (s.showP _).1 = (s.showP x).1 + t
  rw [fst_showP, fst_showP, Pi.add_apply, tx_zero]

lemma z_shift (x : V 4) (t : ℝ) : s.z (x + tx t 0) = s.z x := by
  rw [← z_showP, ← z_showP s x, showP_shift, ESU.z_shift]

lemma jacmat_shift (x : V 4) (t : ℝ) : jacmat (fun y => y + tx t 0) x = 1 := by
  rw [← jacmat_id (z := x)]
  simp only [jacmat_eq_jac, jac_flat]
  exact congrArg _ (fderiv_add_const (f := id) _)

lemma fullJac_shift (x : V 4) (t : ℝ) :
    s.fullJac (x + tx t 0) = s.fullJac x := by
  have he := s.fullJac_transform (r := fun y => y + tx t 0)
    (contDiff_id.add contDiff_const) (ESU.cd_shift t)
    (funext (fun y => s.showP_shift y t)) (x := x) 1
    (by rw [ESU.jac_shift, Matrix.one_mul, Matrix.mul_one]; rfl)
  rwa [jacmat_shift, Matrix.mul_one, Matrix.one_mul] at he

lemma jac_shift (hx : x ∈ s.dom) (t : ℝ) :
    s.jac (x + tx t 0) = s.jac x := by
  rw [s.jac_full ((s.mem_shift t).mpr hx), s.jac_full hx, fullJac_shift]

lemma toCoord_shift (hx : x ∈ s.dom) (t : ℝ) :
    s.toCoord (s.showP (x + tx t 0)) = s.toCoord (s.showP x) := by
  rw [← inv_eq_right_inv (s.jac_mul_toCoord ((s.mem_shift t).mpr hx)), s.jac_shift hx,
    inv_eq_right_inv (s.jac_mul_toCoord hx)]

lemma foot_eq (x : V 4) : foot x = x + tx (-(x 0)) 0 := by
  simpa only [add_neg_cancel, add_zero, foot, tx_sp] using tx_add (x 0) (-(x 0)) (sp x) 0

lemma mem_foot : foot x ∈ s.dom ↔ x ∈ s.dom := by rw [foot_eq, mem_shift]

lemma z_foot (x : V 4) : s.z (foot x) = s.z x := by rw [foot_eq, z_shift]

lemma jac_foot (hx : x ∈ s.dom) : s.jac (foot x) = s.jac x := by
  rw [foot_eq, s.jac_shift hx]

lemma isCompact_stripe : IsCompact (foot '' s.stripe) := by
  let K : Set ESU := {0} ×ˢ {q | -(3/5 : ℝ) ≤ S3.z q}
  have hc : IsCompact K :=
    isCompact_singleton.prod
      (isClosed_le continuous_const (S3.cm_z (k := 1)).continuous).isCompact
  have ho {p : ESU} (hp : p ∈ K) : ESU.z p ≠ -1 :=
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < -(3/5)) hp.2).ne'
  have e : foot '' s.stripe = s.back '' K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨?_, ?_⟩, s.back_showP (s.mem_foot.mpr hx.1)⟩
      · rw [fst_showP, foot, tx_zero]
        rfl
      · change _ ≤ ESU.z _
        rw [z_showP, z_foot]
        exact hx.2
    · rintro ⟨p, hp, rfl⟩
      refine ⟨s.back p, ⟨s.back_mem (ho hp), ?_⟩, ?_⟩
      · rw [← z_showP, s.showP_back (ho hp)]
        exact hp.2
      · have h : s.back p 0 = 0 := by
          rw [← fst_showP s (s.back p), s.showP_back (ho hp)]
          exact hp.1
        rw [foot, ← h, tx_sp]
  rw [e]
  exact hc.image_of_continuousOn fun _ hp =>
    (s.cdAt_back (k := 1) (ho hp)).continuousAt.continuousWithinAt

/-! ## The defining function -/

lemma Ederiv_showP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hx : x ∈ s.dom) (hf : CmAt ESU 1 f (s.showP x)) (i : Fin 4) :
    Ederiv i f (s.showP x) =
    fderiv ℝ (f ∘ s.showP) x ((s.toCoord (s.showP x)).col i) := by
  have h := frD_chart ESU.frame hf s.isChart
    (by rw [s.chart_source]; exact s.showP_off hx) i
  rw [show s.chart (s.showP x) = x from s.back_showP hx] at h
  exact h

def dz (x : V 4) : V 4 := fun i => pd i s.z x

lemma deriv_z (x v : V 4) : fderiv ℝ s.z x v = s.dz x ⬝ᵥ v :=
  (fderiv_apply_eq_sum_pd _ _ _).trans (dotProduct_comm ..)

lemma dz_toCoord (hx : x ∈ s.dom) :
    (s.toCoord (s.showP x))ᵀ *ᵥ s.dz x = Recipe.normal (s.showP x) := by
  funext i
  have h := s.Ederiv_showP hx (ESU.cm_z _) i
  rw [show ESU.z ∘ s.showP = s.z from funext s.z_showP,
    s.deriv_z, Ederiv_z, dotProduct_comm] at h
  exact h.symm

lemma deriv_z_toCoord (hx : x ∈ s.dom) (v : V 4) :
    fderiv ℝ s.z x (s.toCoord (s.showP x) *ᵥ v) = Recipe.normal (s.showP x) ⬝ᵥ v := by
  rw [deriv_z, dotProduct_mulVec, ← mulVec_transpose, s.dz_toCoord hx]

lemma deriv_z_ne (hx : x ∈ s.dom) (hz : s.z x = 0) : fderiv ℝ s.z x ≠ 0 := by
  intro h
  have e := s.deriv_z_toCoord hx (Recipe.normal (s.showP x))
  rw [h, _root_.zero_apply, Recipe.normal_dot, s.z_showP, hz] at e
  norm_num at e

lemma frequently_pos (hx : x ∈ s.dom) (hz : 0 ≤ s.z x) : ∃ᶠ y in 𝓝 x, 0 < s.z y := by
  intro h
  have e : s.z x = 0 := le_antisymm (not_lt.mp h.self_of_nhds) hz
  have hm : IsLocalMax s.z x := h.mono fun _ hy => le_trans (not_lt.mp hy) hz
  exact s.deriv_z_ne hx e hm.fderiv_eq_zero

lemma frequently_off (hx : x ∈ s.dom) : ∃ᶠ y in 𝓝 x, s.z y ≠ 0 := by
  by_cases h : s.z x = 0
  · exact (s.frequently_pos hx h.ge).mono fun _ hy => hy.ne'
  · exact fun hh => hh.self_of_nhds h

/-! ## Coordinate changes -/

variable (t : Skin)

lemma change_mem (hx : x ∈ s.dom) : s.change t x ∈ t.dom :=
  t.back_mem (s.showP_off hx)

lemma showP_change (hx : x ∈ s.dom) : t.showP (s.change t x) = s.showP x :=
  t.showP_back (s.showP_off hx)

lemma z_change (hx : x ∈ s.dom) : t.z (s.change t x) = s.z x := by
  rw [← z_showP, s.showP_change t hx, z_showP]

lemma contDiffAt_change (hx : x ∈ s.dom) : ContDiffAt ℝ k (s.change t) x :=
  cdAt_flat_iff.mp ((t.cdAt_back (s.showP_off hx)).comp _ (s.cd_showP _))

lemma jacmat_change (hx : x ∈ s.dom) :
    jacmat (s.change t) x = t.toCoord (s.showP x) * s.jac x := by
  rw [s.jac_full hx, toCoord, fullJac, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ESU.frame _), ESU.frame_mul_coframe, Matrix.one_mul]
  exact jac_comp (M := flat 4) (f := s.showP) x (t.cdAt_back (s.showP_off hx)) (s.cd_showP x)

lemma det_toCoord (hp : ESU.z p ≠ -1) : (s.toCoord p).det ≠ 0 := by
  rw [← s.showP_back hp]
  exact det_ne (s.toCoord_mul_jac (s.back_mem hp))

lemma det_change (hx : x ∈ s.dom) : (jacmat (s.change t) x).det ≠ 0 := by
  rw [s.jacmat_change t hx, Matrix.det_mul]
  exact mul_ne_zero (t.det_toCoord (s.showP_off hx)) (s.det_jac hx)

lemma pull_read (hx : x ∈ s.dom) (g : V 4 → MM) :
    pull (s.read t g x) (s.toCoord (s.showP x)) = t.framed g (s.showP x) := by
  rw [read, ← pull_mul, s.jacmat_change t hx, Matrix.mul_assoc, s.jac_mul_toCoord hx, Matrix.mul_one]
  rfl

lemma framed_read_eq (g : V 4 → MM) (hp : ESU.z p ≠ -1) :
    s.framed (s.read t g) p = t.framed g p := by
  rw [← s.showP_back hp, s.framed_showP _ (s.back_mem hp), s.pull_read t (s.back_mem hp)]

/-! ## Comparison of jet norms -/

lemma compare_stripe (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x}, x ∈ s.stripe → ∀ {f : ESU → E}, CmAt ESU n f (s.showP x) →
      eNorm n f (s.showP x) ≤ C * jnorm n (f ∘ s.showP) x ∧
      jnorm n (f ∘ s.showP) x ≤ C * eNorm n f (s.showP x) := by
  have h : ∃ C : ℝ, 0 < C ∧ ∀ p : ESU, -(3/5) ≤ ESU.z p →
      ∀ f : ESU → E, CmAt ESU n f p →
        eNorm n f p ≤ C * jnorm n (f ∘ s.showP) (s.back p) ∧
        jnorm n (f ∘ s.showP) (s.back p) ≤ C * eNorm n f p := by
    have hb : -(1 : ℝ) < -(3/5) := by norm_num
    cases s
    · exact ESU.exists_compare_stereo n E hb
    · obtain ⟨C, hC, he⟩ := ESU.exists_compare_log n E (Real.arccos_lt_pi.mpr hb)
      exact ⟨C, hC, fun p hp => he p (Real.arccos_le_arccos hp)⟩
  obtain ⟨C, hC, he⟩ := h
  refine ⟨C, hC, fun {x} hx {_} hf => ?_⟩
  have := he (s.showP x) (by rw [z_showP]; exact hx.2) _ hf
  rwa [s.back_showP hx.1] at this

/-! ## Background metric -/

lemma bg_fullJac (x : V 4) : s.bg x = pull ESU.eta (s.fullJac x) := by
  rw [fullJac, pull_mul]
  cases s
  · exact congrFun ESU.inChart_compact_stereo.symm x
  · exact congrFun ESU.inChart_compact_log.symm x

lemma contDiff_bg : ContDiff ℝ k s.bg := by
  rw [funext s.bg_fullJac]
  exact (s.contDiff_fullJac.matrix_transpose.matrix_mul contDiff_const).matrix_mul
    s.contDiff_fullJac

lemma twisted_bg_eq : twisted s.bg = s.bg := by
  funext x
  rw [twisted, bg_fullJac, bg_fullJac, ← pull_mul, fullJac_twist, pull_mul, pull_eta_mirrorRot]

lemma bg_shift (x : V 4) (t : ℝ) : s.bg (x + tx t 0) = s.bg x := by
  rw [bg_fullJac, bg_fullJac, fullJac_shift]

lemma bg_pull (hx : x ∈ s.dom) : s.bg x = pull ESU.eta (s.jac x) := by
  rw [s.jac_full hx, bg_fullJac]

lemma pull_bg (hx : x ∈ s.dom) :
    pull (s.bg x) (s.toCoord (s.showP x)) = ESU.eta := by
  rw [s.bg_pull hx, ← pull_mul, s.jac_mul_toCoord hx, pull_one]

lemma framed_bg_eq (hp : ESU.z p ≠ -1) : s.framed s.bg p = ESU.eta := by
  rw [← s.showP_back hp, s.framed_showP _ (s.back_mem hp), s.pull_bg (s.back_mem hp)]

lemma isSymm_bg (x : V 4) : (s.bg x).IsSymm := by
  rw [bg_fullJac]
  exact Matrix.IsSymm.pull Recipe.eta_transpose _

/-! ## Atlas -/

lemma chartAt (hx : x ∈ s.dom) : s.ChartAt x (s.showP x) where
  mem := hx
  off := s.showP_off hx
  time := (s.fst_showP x).symm
  z := (s.z_showP x).symm
  showP := rfl
  back := s.back_showP hx
  show_cd := s.cd_showP x
  back_cd := s.cdAt_back (s.showP_off hx)
  coord_cm := s.cmAt_toCoord (s.showP_off hx)
  jac_cd := s.contDiffAt_jac hx
  coord_det := s.det_toCoord (s.showP_off hx)
  jac_eq_inv := rfl
  jac_eq := s.jac_full hx
  bg := s.bg_pull hx
  twisted := s.showP_twist x

end Skin

theorem atlas : Atlas where
  source := Skin.chart_source
  target := Skin.chart_target
  open_dom := Skin.isOpen_dom
  at_showP := Skin.chartAt
  at_back s _ hp := by
    have := s.chartAt (s.back_mem hp)
    rwa [s.showP_back hp] at this
  twist_mem s _ := s.twist_mem_iff
  twisted_bg := Skin.twisted_bg_eq
  cd_z s := s.contDiff_z
  cd_bg s := s.contDiff_bg
  dz_ne := Skin.deriv_z_ne
  framed_bg := Skin.framed_bg_eq
  framed_read s t g _ hp := s.framed_read_eq t g hp
  compact := Skin.isCompact_stripe
  foot_mem s := s.mem_foot.mpr
  foot_jac := Skin.jac_foot
  foot_bg s x := by rw [Skin.foot_eq, Skin.bg_shift]
  foot_z := Skin.z_foot
  shift_showP s _ _ t := s.showP_shift _ t
  ed_le_jnorm s E _ _ _ w := by
    obtain ⟨C, hC, he⟩ := s.compare_stripe E w.length
    refine ⟨C, hC, fun hx hf => ?_⟩
    exact (norm_frDs_le_frNorm le_rfl).trans
      (he hx (hf.of_le (WithTop.coe_le_coe.mpr le_top))).1
  jnorm_le_ed s E _ _ _ n := by
    obtain ⟨C, hC, he⟩ := s.compare_stripe E n
    refine ⟨C, hC, fun hx hf hb => ?_⟩
    exact (he hx (hf.of_le (WithTop.coe_le_coe.mpr le_top))).2.trans
      (mul_le_mul_of_nonneg_left (frNorm_le_iff.mpr hb) hC.le)

variable {p : ESU} {x : V 4} {k : ℕ∞ω}

/-! ## Division through the wall -/

namespace Recipe
open scoped PolyFamily VRing
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma nhds_off_neBot (p : ESU) : (𝓝[{q | ESU.z q ≠ 0}] p).NeBot := by
  by_cases hz : ESU.z p = 0
  · let s := Skin.disk
    have hp : ESU.z p ≠ -1 := by simp [hz]
    rw [← s.showP_back hp, ← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_frequently]
    intro h
    exact s.frequently_off (s.back_mem hp)
      (((s.cd_showP (k := 1) _).continuousAt.eventually h).mono (by
        simp only [mem_ofPred_eq, Skin.z_showP]; exact fun _ => id))
  · exact nhdsWithin_neBot_of_mem hz

lemma divide_eq {f g : ESU → E} (hg : ContinuousAt g p)
    (he : (fun q => ESU.z q • g q) =ᶠ[𝓝 p] f) :
    divide f p = g p := by
  have := nhds_off_neBot p
  unfold divide
  split
  · refine Tendsto.limUnder_eq (hg.continuousWithinAt.tendsto.congr' ?_)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h hz
    rw [← h, inv_smul_smul₀ hz]
  · next hz => rw [← he.self_of_nhds, inv_smul_smul₀ hz]

lemma divide_zero : divide (0 : ESU → E) = 0 := by
  funext p
  exact divide_eq (g := 0) continuousAt_const (.of_forall fun _ => smul_zero _)

lemma cm_divide [FiniteDimensional ℝ E] {f : ESU → E} (hk : k ≤ ∞)
    (hf : CmAt ESU (k+1) f p)
    (he : ∀ᶠ q in 𝓝 p, ESU.z q = 0 → f q = 0) :
    CmAt ESU k (divide f) p := by
  by_cases hz : ESU.z p = 0
  · let s := Skin.disk
    have hp : ESU.z p ≠ -1 := by simp [hz]
    let x := s.back p
    let g := Division.quot s.z (f ∘ s.showP)
    have hb : s.showP x = p := s.showP_back hp
    have hv : ∀ᶠ y in 𝓝 x, s.z y = 0 → (f ∘ s.showP) y = 0 := by
      rw [← hb] at he
      filter_upwards [(s.cd_showP (k := 1) x).continuousAt.eventually he] with y h
      rwa [s.z_showP] at h
    have hg : CmAt ESU k (g ∘ s.back) p := by
      refine CmAt.comp _ (cmAt_flat_iff.mpr ?_) (s.cdAt_back hp)
      apply Division.contDiffAt_quot hk s.contDiff_z.contDiffAt _ _ hv
      · rw [← hb] at hf
        exact cmAt_flat_iff.mp (hf.comp (M := flat 4) (p := s.showP) x (s.cd_showP _))
      · exact s.deriv_z_ne (s.back_mem hp) (by rwa [← s.z_showP, hb])
    have hg' : (fun q => ESU.z q • (g ∘ s.back) q) =ᶠ[𝓝 p] f := by
      filter_upwards [(s.cdAt_back (k := 1) hp).continuousAt.eventually hv,
        (ESU.cm_z (k := 1) _).continuousAt.eventually_ne hp] with q h ho
      have eq := Division.smul_quot h
      rwa [← s.z_showP, Function.comp_apply, s.showP_back ho] at eq
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hg'.eventuallyEq_nhds,
      (hg.of_le (show 0 ≤ k from bot_le)).eventually ESU.reg (by decide)] with q h hc
    exact divide_eq hc.continuousAt h
  · have hc := ESU.cm_z (k := k) p
    refine ((hc.inv hz).smul (hf.of_le le_self_add)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually_ne hz] with q h
    rw [divide, ite_eq_right h]

lemma divide_congr {f g : ESU → E} (he : f =ᶠ[𝓝 p] g) :
    divide f p = divide g p := by
  unfold divide
  split
  · refine congrArg lim (Filter.map_congr ?_)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with q h
    rw [h]
  · rw [he.self_of_nhds]

lemma divide_shift (f : ESU → E) (t : ℝ) (p : ESU) :
    divide (f ∘ ESU.shift t) p = divide f (ESU.shift t p) := by
  have em : map (ESU.shift t) (𝓝 p) = 𝓝 (ESU.shift t p) := by
    refine le_antisymm ((ESU.cd_shift (k := 1) t p).continuousAt.tendsto) ?_
    have h := (ESU.cd_shift (k := 1) (-t) (ESU.shift t p)).continuousAt.tendsto
    have e (r : ℝ) (q : ESU) : ESU.shift (-r) (ESU.shift r q) = q :=
      Prod.ext (add_neg_cancel_right _ _) rfl
    rw [e] at h
    have e' : ESU.shift t ∘ ESU.shift (-t) = id := by
      have := e (-t)
      rw [neg_neg] at this
      exact funext this
    simpa only [map_map, e', map_id] using Filter.map_mono (m := ESU.shift t) h
  unfold divide
  rw [ESU.z_shift]
  split
  · let s := {q | ESU.z q ≠ 0}
    have ew : map (ESU.shift t) (𝓝[s] p) = 𝓝[s] (ESU.shift t p) := by
      unfold nhdsWithin
      rw [← em, ← Filter.map_inf_principal_preimage]
      rfl
    rw [← ew, limUnder, limUnder, map_map]
    rfl
  · rfl

/-! ## The lift is local -/

section Local

variable {f g : ESU → MM}

lemma frame_congr (he : f =ᶠ[𝓝 p] g) : frame f =ᶠ[𝓝 p] frame g :=
  he.mono fun q h => congrArg (coframeAt q) h

lemma scale_congr (he : f =ᶠ[𝓝 p] g) : scale f p = scale g p :=
  divide_congr ((frame_congr he).mono fun _ h => congrArg (scaleNum _) h)

variable [GeoExterior]

lemma gamma_congr (he : f =ᶠ[𝓝 p] g) : gamma f p = gamma g p := by
  rw [gamma, gamma, (frame_congr he).self_of_nhds, scale_congr he]
  apply congrArg (fun d => spin _ d _)
  exact Ed₁_congr ((frame_congr he).mono fun _ h => congrArg Matrix.col h)

lemma conn_congr (he : f =ᶠ[𝓝 p] g) : conn f p = conn g p := by
  rw [conn, conn, (frame_congr he).self_of_nhds, scale_congr he, gamma_congr he]
  apply congrArg
  exact divide_congr (he.eventuallyEq_nhds.mono
    fun _ h => congrArg (spinNum _) (gamma_congr h))

lemma spinCurv_congr {A B : ESU → Frm TAlg} (he : A =ᶠ[𝓝 p] B) :
    spinCurv A p = spinCurv B p := by
  rw [spinCurv, spinCurv, he.self_of_nhds, Ed₁_congr he]

lemma field_congr (he : f =ᶠ[𝓝 p] g) : field f p = field g p := by
  have hc : conn f =ᶠ[𝓝 p] conn g := he.eventuallyEq_nhds.mono fun _ => conn_congr
  exact divide_congr (hc.eventuallyEq_nhds.mono fun _ => spinCurv_congr)

lemma lift_congr (he : f =ᶠ[𝓝 p] g) : lift f p = lift g p := by
  rw [lift, lift, conn_congr he, field_congr he]

end Local

/-! ## Stationarity -/

section Shift
variable (f : ESU → MM) (t : ℝ)

lemma Ed₁_shift (g : ESU → Frm E) (t : ℝ) (p : ESU) :
    Ed₁ (g ∘ ESU.shift t) p = Ed₁ g (ESU.shift t p) := by
  unfold Ed₁
  apply congrArg
  funext i j
  unfold ED₁
  simp only [Function.comp_def, Ederiv_shift]

lemma frame_shift : frame (f ∘ ESU.shift t) = frame f ∘ ESU.shift t := rfl

lemma scale_shift : scale (f ∘ ESU.shift t) = scale f ∘ ESU.shift t := by
  funext p
  exact divide_shift (fun q => scaleNum (normal q) (frame f q)) t p

lemma gamma_shift : gamma (f ∘ ESU.shift t) = gamma f ∘ ESU.shift t := by
  funext p
  rw [Function.comp_apply, gamma, gamma, ← Ed₁_shift, scale_shift]
  rfl

lemma correctionP_shift : correctionP (f ∘ ESU.shift t) = correctionP f ∘ ESU.shift t := by
  funext p
  rw [Function.comp_apply, correctionP, correctionP, gamma_shift, ← divide_shift]
  rfl

lemma conn_shift : conn (f ∘ ESU.shift t) = conn f ∘ ESU.shift t := by
  funext p
  rw [Function.comp_apply, conn_eq, conn_eq, gamma_shift, scale_shift, correctionP_shift]
  rfl

lemma spinCurv_shift (A : ESU → Frm TAlg) (t : ℝ) :
    spinCurv (A ∘ ESU.shift t) = spinCurv A ∘ ESU.shift t := by
  funext p
  rw [Function.comp_apply, spinCurv, spinCurv, Ed₁_shift, Function.comp_apply]

lemma lift_shift (p : ESU) : lift (f ∘ ESU.shift t) p = lift f (ESU.shift t p) := by
  rw [lift_pack, lift_pack, field_eq, field_eq, conn_shift, spinCurv_shift, divide_shift]
  rfl

end Shift

/-! ## Regularity -/

variable [GeoExterior]
variable {f : ESU → MM}

def Close (f : ESU → MM) (p : ESU) := ‖f p - ESU.eta‖ < radius

lemma cm_normal : Cm ESU ∞ normal := fun p => (cm_I₀ p).snd.fst

lemma cm_frame (hk : k ≤ ∞) (hc : Close f p) (hf : CmAt ESU k f p) :
    CmAt ESU k (frame f) p := by
  have ht : ContDiff ℝ k taper := by poly_fam
  exact ((((cm_normal p).of_le hk).postcomp ht.contDiffAt).prodMk hf).postcomp
    ((cd_coframe (readyAt hc).smooth).of_le hk)

/-- The three vanishing tests at the wall. -/
def Test1 (f : ESU → MM) (p : ESU) : Prop :=
  ESU.z p = 0 → scaleNum (normal p) (frame f p) = 0

def Test2 (f : ESU → MM) (p : ESU) : Prop :=
  ESU.z p = 0 → spinNum (normal p) (gamma f p) = 0

def Test3 (f : ESU → MM) (p : ESU) : Prop :=
  ESU.z p = 0 → spinCurv (conn f) p = 0

structure RegSpin (k : ℕ∞ω) (f : ESU → MM) (p : ESU) : Prop where
  frame_cd : CmAt ESU (k+1) (frame f) p
  scale_cd : CmAt ESU k (scale f) p
  gamma_cd : CmAt ESU k (gamma f) p

structure RegConn (k : ℕ∞ω) (f : ESU → MM) (p : ESU) : Prop
    extends RegSpin (k+1) f p where
  correction_cd : CmAt ESU k (correctionP f) p
  conn_cd : CmAt ESU k (conn f) p

structure Regular (k : ℕ∞ω) (f : ESU → MM) (p : ESU) : Prop
    extends RegConn (k+1+1) f p where
  field_cd : CmAt ESU k (field f) p
  lift_cd : CmAt ESU k (lift f) p

omit [GeoExterior] in
private lemma plus_one (hk : k ≤ ∞) : k+1 ≤ ∞ := (add_le_add_left hk 1).trans (by decide)

lemma regSpin (hk : k ≤ ∞) (hc : Close f p) (hf : CmAt ESU (k+1) f p)
    (h₁ : ∀ᶠ q in 𝓝 p, Test1 f q) :
    RegSpin k f p := by
  have he := cm_frame (plus_one hk) hc hf
  have hw : CmAt ESU k (scale f) p := by
    have h : ContDiff ℝ (k+1) (Function.uncurry scaleNum) := by poly_fam
    exact cm_divide hk
      ((((cm_normal p).of_le (plus_one hk)).prodMk he).postcomp h.contDiffAt) h₁
  refine ⟨he, hw, ?_⟩
  have h : ContDiff ℝ (k+1) (fun e : MM => e.col) := by poly_fam
  exact ((he.of_le le_self_add).prodMk
    ((cmAt_Ed₁ hk (he.postcomp h.contDiffAt)).prodMk hw)).postcomp
      (cd_spin (readyAt hc).det _ _)

lemma RegSpin.conn (hk : k ≤ ∞) (h : RegSpin (k+1) f p)
    (h₂ : ∀ᶠ q in 𝓝 p, Test2 f q) :
    RegConn k f p := by
  have hu : CmAt ESU k (correctionP f) p := by
    have hcd : ContDiff ℝ (k+1) (Function.uncurry spinNum) := by poly_fam
    exact cm_divide hk
      ((((cm_normal p).of_le (plus_one hk)).prodMk h.gamma_cd).postcomp hcd.contDiffAt) h₂
  have hcd : ContDiff ℝ k (fun x : MM × Frm ℝ × Frm LorAlg × Frm (V 4) =>
      connection x.1 x.2.1 x.2.2.1 x.2.2.2) := by poly_fam
  exact ⟨h, hu,
    ((h.frame_cd.of_le (le_trans le_self_add le_self_add)).prodMk
      ((h.scale_cd.of_le le_self_add).prodMk
        ((h.gamma_cd.of_le le_self_add).prodMk hu))).postcomp hcd.contDiffAt⟩

lemma cm_curv (hk : k ≤ ∞) {A : ESU → Frm TAlg} (h : CmAt ESU (k+1) A p) :
    CmAt ESU k (fun q => curv (A q) (Ed₁ A q)) p := by
  have hcd : ContDiff ℝ k (Function.uncurry curv) := by poly_fam
  exact ((h.of_le le_self_add).prodMk (cmAt_Ed₁ hk h)).postcomp hcd.contDiffAt

lemma cm_spinCurv (hk : k ≤ ∞) {A : ESU → Frm TAlg} (h : CmAt ESU (k+1) A p) :
    CmAt ESU k (spinCurv A) p := by
  have hcd : ContDiff ℝ k (map₂ TAlg.γ) := by poly_fam
  exact (cm_curv hk h).postcomp hcd.contDiffAt

lemma RegConn.regular (hk : k ≤ ∞) (h : RegConn (k+1+1) f p)
    (h₃ : ∀ᶠ q in 𝓝 p, Test3 f q) :
    Regular k f p := by
  have hr : CmAt ESU k (field f) p :=
    cm_divide hk (cm_spinCurv (plus_one hk) h.conn_cd) h₃
  refine ⟨h, hr, ?_⟩
  rw [funext (lift_pack f)]
  have hcd : ContDiff ℝ k (fun x : Tcr × Frm TAlg × Two LorAlg =>
      pack x.1 (x.2.1 - ESU.A₀) x.2.2) := by poly_fam
  exact (((cm_I₀ p).of_le hk).prodMk
    ((h.conn_cd.of_le (le_trans le_self_add le_self_add)).prodMk hr)).postcomp hcd.contDiffAt

lemma regular (hk : k ≤ ∞) (hc : Close f p) (hf : CmAt ESU (k+1+1+1+1) f p)
    (h₁ : ∀ᶠ q in 𝓝 p, Test1 f q)
    (h₂ : ∀ᶠ q in 𝓝 p, Test2 f q)
    (h₃ : ∀ᶠ q in 𝓝 p, Test3 f q) :
    Regular k f p := by
  have hk' := plus_one (plus_one hk)
  exact ((regSpin (plus_one hk') hc hf h₁).conn hk' h₂).regular hk h₃

lemma regular_off (hz : ESU.z p ≠ 0) (hk : k ≤ ∞) (hc : Close f p)
    (hf : CmAt ESU (k+1+1+1+1) f p) :
    Regular k f p := by
  apply regular hk hc hf
  all_goals
    exact ((ESU.cm_z (k := 1) p).continuousAt.eventually_ne hz).mono
      fun _ h h' => (h h').elim

/-! ## Torsion -/

omit [GeoExterior] in
lemma Close.det (hc : Close f p) : (frame f p).det ≠ 0 := (readyAt hc).det

lemma torsion_iff (hc : Close f p)
    {A : ESU → Frm TAlg} (hA : CmAt ESU 1 A p)
    (he : (fun q i => (A q i).e) =ᶠ[𝓝 p] fun q => (frame f q).col)
    (hw : (fun i => (A p i).lam) = scale f p) :
    map₂ TAlg.e (curv (A p) (Ed₁ A p)) = 0 ↔ (fun i => (A p i).γ) = gamma f p := by
  let g := fun i => (A p i).γ
  let u := regularP (frame f p) - (fun i => (A p i).p)
  have e : A p = connection (frame f p) (scale f p) g u := by
    funext i
    exact Prod.ext (congrFun hw i) (Prod.ext (congrFun he.self_of_nhds i)
      (Prod.ext (sub_sub_cancel (regularP (frame f p) i) (A p i).p).symm rfl))
  change _ ↔ g = gamma f p
  rw [e, curv_e, add_eq_zero_iff_eq_neg,
    ← Ed₁_linear (b := TAlg.e) (by poly_fam) hA, Ed₁_congr he,
    ← spin_solve hc.det]
  exact (rotation_bijective hc.det).injective.eq_iff

lemma torsion_conn (hc : Close f p) (h : CmAt ESU 1 (conn f) p) :
    map₂ TAlg.e (curv (conn f p) (Ed₁ (conn f) p)) = 0 :=
  (torsion_iff hc h (EventuallyEq.refl _ _) rfl).mpr rfl

/-! ## Empty background -/

local notation "empty" => (fun _ : ESU => ESU.eta)

omit [GeoExterior] in
lemma frame_empty : frame empty = fun _ => 1 :=
  funext fun _ => coframe_eta _

omit [GeoExterior] in
lemma scale_empty : scale empty = 0 := by
  have h : (fun p => scaleNum (normal p) (frame empty p)) = 0 :=
    funext fun p => by rw [scaleNum_eq, frame_empty, Matrix.transpose_one,
      Matrix.one_mulVec, sub_self]; rfl
  rw [scale, h, divide_zero]

omit [GeoExterior] in
lemma close_empty (p : ESU) : Close empty p := by
  simpa only [Close, sub_self, norm_zero] using safe_radius.1

lemma curv_empty (p : ESU) : curv ESU.A₀ (Ed₁ (fun _ => ESU.A₀) p) = 0 :=
  flat_A₀ p

lemma gamma_empty : gamma empty = fun _ i => (ESU.A₀ i).γ := by
  funext p
  symm
  refine (torsion_iff (close_empty p) (A := fun _ => ESU.A₀) cmAt_const ?_ ?_).mp ?_
  · rw [frame_empty]
    exact Eventually.of_forall fun _ => by vring
  · rw [scale_empty]
    rfl
  · rw [curv_empty]
    rfl

lemma correction_empty : correctionP empty = 0 := by
  have e (n : V 4) : spinNum n (fun i => (ESU.A₀ i).γ) = 0 := by vring
  rw [correctionP, gamma_empty]
  simp only [e]
  exact divide_zero

lemma conn_empty : conn empty = fun _ => ESU.A₀ := by
  funext p
  rw [conn_eq, frame_empty, scale_empty, gamma_empty, correction_empty, Pi.zero_apply,
    Pi.zero_apply]
  vring

lemma field_empty : field empty = 0 := by
  have e : spinCurv (conn empty) = 0 := by
    funext p
    rw [conn_empty, spinCurv, curv_empty]
    rfl
  rw [field_eq, e, divide_zero]

lemma lift_empty : lift empty = 0 := by
  funext p
  rw [lift_pack, conn_empty, field_empty, sub_self]
  exact (linear_pack _).map_zero

end Recipe

namespace Skin
open Recipe

variable (s : Skin)

lemma near_iff (hx : x ∈ s.dom) (g : V 4 → MM) :
    s.Near x (g x) ↔ Close (s.framed g) (s.showP x) := by
  rw [Close, s.framed_showP _ hx]
  rfl

lemma near_background (hx : x ∈ s.dom) : s.Near x (s.bg x) := by
  rw [Near, s.pull_bg hx, sub_self, norm_zero]
  exact safe_radius.1

lemma coordContDiffAt (hx : x ∈ s.dom) :
    ContDiffAt ℝ k (fun y => s.toCoord (s.showP y)) x :=
  cmAt_flat_iff.mp
    ((s.cmAt_toCoord (s.showP_off hx)).comp
      (M := flat 4) (p := s.showP) x (s.cd_showP x))

lemma near_eventually (hx : x ∈ s.dom) {g} (hg : s.Near x g) :
    ∀ᶠ q in 𝓝 (x, g), s.Near q.1 q.2 := by
  have ht : ContinuousAt (fun q => s.toCoord (s.showP q.1)) (x, g) :=
    (s.coordContDiffAt (k := 1) hx).continuousAt.comp
      (x := (x,g)) (f := Prod.fst) continuousAt_fst
  exact ((((ht.matrix_transpose.matrix_mul continuousAt_snd).matrix_mul ht).sub
    continuousAt_const).norm).eventually (gt_mem_nhds hg)

lemma Seat.eventually {s : Skin} {g r} (h : s.Seat g r x) :
    ∀ᶠ y in 𝓝 x, s.Seat g r y := by
  filter_upwards [s.nhds_dom h.mem, h.smooth.eventually (by decide),
    h.resid.eventually (by decide),
    (continuousAt_id.prodMk_nhds h.smooth.continuousAt).eventually
      (s.near_eventually h.mem h.near),
    h.symm.eventually_nhds, h.euler.eventually_nhds]
    with _ hy hg hr hn hs he
  exact ⟨hy, hg, hr, hn, hs, he⟩

variable {g g' : V 4 → MM}

lemma tendsto_back (hx : x ∈ s.dom) : Tendsto s.back (𝓝 (s.showP x)) (𝓝 x) := by
  simpa only [s.back_showP hx] using
    (s.cdAt_back (k := 1) (s.showP_off hx)).continuousAt.tendsto

lemma framed_congr (hx : x ∈ s.dom) (he : g =ᶠ[𝓝 x] g') :
    s.framed g =ᶠ[𝓝 (s.showP x)] s.framed g' := by
  filter_upwards [(s.tendsto_back hx).eventually he] with p hp
  rw [framed, framed, hp]

lemma cm_framed (hx : x ∈ s.dom) (hg : ContDiffAt ℝ k g x) :
    CmAt ESU k (s.framed g) (s.showP x) := by
  have hb := s.cdAt_back (k := k) (s.showP_off hx)
  have hm : CmAt ESU k (g ∘ s.back) (s.showP x) :=
    CmAt.comp _ (cmAt_flat_iff.mpr (by rwa [s.back_showP hx])) hb
  have h : ContDiff ℝ k (Function.uncurry (pull : MM → MM → MM)) := by
    exact (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  exact (hm.prodMk (s.cmAt_toCoord (s.showP_off hx))).postcomp h.contDiffAt

lemma eventually_showP (hx : x ∈ s.dom) {P : ESU → Prop} :
    (∀ᶠ q in 𝓝 (s.showP x), P q) ↔ ∀ᶠ y in 𝓝 x, P (s.showP y) := by
  refine ⟨(s.cd_showP (k := 1) x).continuousAt.eventually, fun h => ?_⟩
  filter_upwards [(s.tendsto_back hx).eventually h,
    (ESU.cm_z (k := 1) _).continuousAt.eventually_ne (s.showP_off hx)]
    with q hq ho
  rwa [s.showP_back ho] at hq

lemma framed_background (hx : x ∈ s.dom) :
    s.framed s.bg =ᶠ[𝓝 (s.showP x)] fun _ => ESU.eta :=
  (s.eventually_showP hx).mpr
    ((s.nhds_dom hx).mono fun _ hy => s.framed_bg_eq (s.showP_off hy))

lemma lin_def (g v : V 4 → MM) (p : ESU) :
    s.lin g v p = deriv (fun t : ℝ => s.rep (g + t • v) p) 0 := by
  have e (t : ℝ) : s.framed (g + t • v) = s.framed g + t • s.framed v := by
    funext q
    rw [framed, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
    rfl
  unfold rep
  simp only [e]
  rfl

lemma framed_shift (hx : x ∈ s.dom) (t : ℝ) :
    (s.framed g) ∘ ESU.shift t =ᶠ[𝓝 (s.showP x)] s.framed (fun y => g (y + tx t 0)) := by
  apply (s.eventually_showP hx).mpr
  filter_upwards [s.nhds_dom hx] with y hy
  rw [Function.comp_apply, ← s.showP_shift, s.framed_showP _ ((s.mem_shift t).mpr hy),
    s.framed_showP _ hy, s.toCoord_shift hy]

variable [GeoExterior]

lemma rep_congr_at (hx : x ∈ s.dom) (he : g =ᶠ[𝓝 x] g') :
    s.rep g (s.showP x) = s.rep g' (s.showP x) :=
  lift_congr (s.framed_congr hx he)

lemma rep_background (hx : x ∈ s.dom) : s.rep s.bg (s.showP x) = 0 := by
  rw [rep, lift_congr (s.framed_background hx), lift_empty]; rfl

lemma lin_congr (hx : x ∈ s.dom) {v v'} (he : g =ᶠ[𝓝 x] g') (hv : v =ᶠ[𝓝 x] v') :
    s.lin g v (s.showP x) = s.lin g' v' (s.showP x) := by
  rw [lin_def, lin_def]
  apply congrArg (fun f => deriv f 0)
  funext t
  exact s.rep_congr_at hx (he.add (hv.const_smul t))

lemma rep_shift (hx : x ∈ s.dom) (t : ℝ) :
    s.rep g (ESU.shift t (s.showP x)) =
    s.rep (fun y => g (y + tx t 0)) (s.showP x) :=
  (lift_shift ..).symm.trans (lift_congr (s.framed_shift hx t))

lemma lin_shift (hx : x ∈ s.dom) (t : ℝ) (g v : V 4 → MM) :
    s.lin g v (ESU.shift t (s.showP x)) =
    s.lin (fun y => g (y + tx t 0)) (fun y => v (y + tx t 0)) (s.showP x) := by
  rw [lin_def, lin_def]
  apply congrArg (fun f => deriv f 0)
  funext c
  exact s.rep_shift hx t

lemma rep_read_eq (t : Skin) (g) (hp : ESU.z p ≠ -1) :
    s.rep (s.read t g) p = t.rep g p :=
  lift_congr (((ESU.cm_z (k := 1) _).continuousAt.eventually_ne hp).mono
    fun _ => s.framed_read_eq t g)

lemma lin_read_eq (t : Skin) (g v) (hp : ESU.z p ≠ -1) :
    s.lin (s.read t g) (s.read t v) p = t.lin g v p := by
  rw [lin_def, lin_def]
  apply congrArg (fun f => deriv f 0)
  funext c
  have e : s.read t (g + c • v) = s.read t g + c • s.read t v := by
    funext x
    rw [read, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
    rfl
  rw [← e, s.rep_read_eq t _ hp]

end Skin
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Geo.atlas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
