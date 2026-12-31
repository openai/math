module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactCoreScribe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreMasked
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Transfer under the camera

Provider of `CovAPI`.

The calculation passes to physical variables on each side, then applies
the coordinate-invariant identities. Thus we don't compute with the second
derivatives of the coded metric directly, for example. Main steps:

* Put regularity and scale facts in one place.
* Check the constraint, its contribution to the equations, and the
  divergence on stress fields. Check the Ward identity thus also
  identifies the residuals.
* Vary the metric in the constraint (via a path of Cartesian metrics).
* Apply differentiated Ward identity at calibration.
* Read off principal band for `out_bandPrin`.

Regularity for differentiating the constraint: this is finite-jet
algebra. We use actual fields, but don't need them to be any smoother
than the expression itself requires.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ _root_.Matrix
open Render _root_.Filter
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

namespace LensAt

open PDE.Ein (Settings gaugePrincipal gaugeBase feed symGrad)

variable {k : ℕ∞ω} {φ : VField} {ℓ : X4 → ℝ} {g : Fabric} {x y : X4}

/-! ## Scaling and physical units -/

section

variable {r : ℝ}

theorem abs_det (r : ℝ) (J : M) :
    |(r • J).det| = (r ^ 2)^2 * |J.det| := by
  rw [det_smul, Fintype.card_fin, abs_mul, ← pow_mul,
    abs_of_nonneg (show 0 ≤ r ^ 4 from pow_mul r 2 2 ▸ sq_nonneg (r ^ 2))]

theorem pullMat_scalar (r : ℝ) (J : M) :
    pullMat (r • J) = r ^ 2 • pullMat J := by
  refine ext_of_mulVec_single fun i => ?_
  rw [smul_mulVec, pullMat_mulVec, pullMat_mulVec, ← pull, pull_smul, map_smul]
  rfl

theorem stressMat_scalar (hr : r ≠ 0) (J : M) :
    stressMat (r • J) = r ^ 2 • weigh J := by
  rw [stressMat, weigh, abs_det, Coord.inv_smul, pullMat_scalar, transpose_smul, inv_pow,
    mul_comm _ |J.det|, mul_smul, sq (r ^ 2), mul_smul, smul_inv_smul₀ (pow_ne_zero _ hr),
    smul_comm]

theorem pullS_scalar (hr : r ≠ 0) (J : M) (H : Hess X4) (a d : X4) :
    pullS (r • J) (r • H) (a,d,0) = pullS J H (r • ((a,d,0) : Settings)) := by
  have hh (k : Ix) : of (fun i j => (r • H) i j k) = r • of (fun i j => H i j k) := rfl
  simp only [Prod.smul_mk, smul_zero, pullS, abs_det,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), transpose_smul,
    Coord.inv_smul, smul_mulVec, mulVec_smul, Pi.zero_apply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, Matrix.smul_apply, hh, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_))
  · dsimp only
    rw [mul_comm, mul_smul, sq, mul_smul, smul_inv_smul₀ hr]
  · simp only [mul_comm r⁻¹, mul_smul, inv_smul_smul₀ hr]

end

/-- Physical Cartesian versions. -/
def settings (d a : VField) (x : X4) : Settings :=
  (rad x)⁻¹ • ((a x,d x,0) : Settings)

def cPhy (c : VField) (x : X4) : X4 := (rad x)⁻¹ • c x
def sPhy (w : Fabric) (x : X4) : G := (rad x)⁻¹ ^ 2 • w x

theorem rne (hx : x ≠ 0) : rad x ≠ 0 := (rad_pos_iff.mpr hx).ne'

theorem settings_phy (h : φ y ≠ 0) (d a : VField) :
    lensS φ d a y = pullSettings φ (settings d a) y :=
  pullS_scalar (inv_ne_zero (rne h)) _ (hess φ y) _ _

theorem cov_phy (φ : VField) (c) :
    lensCov φ c = fun y => (jacmat φ y)ᵀ *ᵥ cPhy c (φ y) := by
  funext y
  rw [lensCov, lensX, cPhy, transpose_smul, smul_mulVec, mulVec_smul]

theorem stress_phy (h : φ y ≠ 0) (w) :
    lensStress φ w y = weigh (jacmat φ y) *ᵥ sPhy w (φ y) := by
  rw [lensStress, lensX, sPhy, stressMat_scalar (inv_ne_zero (rne h)), smul_mulVec, mulVec_smul]

theorem gau_phy (hx : x ≠ 0) (hg : DifferentiableAt ℝ g x) (d a) :
    cPhy (gau d g + a) x = PDE.Ein.C (settings d a) (fun z => mat (g z)) x := by
  have hu : (fun i => mat ((rj1 g x).2 i)) = rad x • grad (fun z => mat (g z)) x :=
    funext fun i => by
      change mat (rad x • pd i g x) = rad x • pd i (mat ∘ g) x
      rw [map_smul, pd_comp mat.differentiableAt hg, mat.fderiv]
  rw [cPhy, Pi.add_apply, gau, puncture_eq _ hx, gaugeFiber, hu, PDE.Ein.gauge, PDE.Ein.C,
    PDE.Ein.gauge, settings, (PDE.Ein.gaugePrincipal_linear _).map_smul, gaugeBase_coeff,
    rj1_fst, add_assoc, smul_add, inv_smul_smul₀ (rne hx)]
  congr 2
  rw [← gaugeBase_add_target]
  simp only [PDE.Ein.target, Prod.mk_add_mk, zero_add, add_zero]

theorem cPhy_cd (hx : x ≠ 0) {c} (hc : ContDiffAt ℝ 1 c x) :
    ContDiffAt ℝ 1 (cPhy c) x :=
  ((contDiffAt_rad hx).inv (rne hx)).smul hc

theorem grad_cPhy (hx : x ≠ 0) {c} (hc : ContDiffAt ℝ 1 c x) :
    (fun i => (rj1 c x).2 i - dir x i • c x) =
      rad x ^ 2 • grad (cPhy c) x := by
  have he : c =ᶠ[𝓝 x] (rad : X4 → ℝ) • cPhy c :=
    (eventually_ne_nhds hx).mono fun _ hz => (smul_inv_smul₀ (rne hz) _).symm
  funext i
  change rad x • pd i c x - dir x i • c x = rad x ^ 2 • pd i (cPhy c) x
  rw [pd, he.fderiv_eq, ← pd, pd_smul (differentiableAt_rad hx)
    ((cPhy_cd hx hc).differentiableAt one_ne_zero), pd_rad _ hx, smul_add,
    show c x = rad x • cPhy c x from he.self_of_nhds,
    smul_comm (dir x i), add_sub_cancel_left, sq, mul_smul]

theorem cut_phy (hx : x ≠ 0) (g d a) {c} (hc : ContDiffAt ℝ 1 c x) :
    sPhy (cut d g c) x = Bfun (settings d a x) (g x) (j1 (cPhy c) x) := by
  have hf (m : M) : feed (0,d x,0) m (c x) = feed (a x,d x,0) m (c x) := rfl
  simp only [sPhy, cut, puncture_eq _ hx, cutFiber, Bfun, settings, j1, rj1_fst, grad_cPhy hx hc]
  rw [smul_comm _ (-2:ℝ), ← mulVec_smul, ← map_smul, smul_sub,
    PDE.Ein.symGrad_linear.map_smul, hf, feed_coeff, cPhy,
    (PDE.Ein.feed_linear _ _).map_smul, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (rne hx)),
    ← inv_pow, pow_two ((rad x)⁻¹), mul_smul]

theorem grav_phy (hx : x ≠ 0) (g) :
    sPhy (grav g) x = ein 0 (j2 g x) := by
  rw [sPhy, grav_physical hx, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (rne hx))]

theorem gravLin_phy (hx : x ≠ 0) (hg : (mat (g x)).det ≠ 0) (h) :
    sPhy (gravLin g h) x = fderiv ℝ (ein 0) (j2 g x) (j2 h x) := by
  rw [sPhy, gravLin_physical hx hg, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (rne hx))]

theorem sPhy_cd (hx : x ≠ 0) {f} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (sPhy f) x :=
  (((contDiffAt_rad hx).inv (rne hx)).pow 2).smul hf

theorem divert_phy (hx : x ≠ 0) (g) {f} (hf : ContDiffAt ℝ 1 f x) :
    divert g f x = rad x ^ 3 • dvg (j1 g x) (j1 (sPhy f) x) := by
  rw [← divert_physical hx g ((sPhy_cd hx hf).differentiableAt one_ne_zero)]
  apply divert_congr .rfl
  filter_upwards [eventually_ne_nhds hx] with z hz
  rw [sPhy, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (rne hz))]

/-! ## Regularity of the lens -/

theorem lower (H : LensAt 2 φ ℓ g y) : LensAt 1 φ ℓ g y :=
  ⟨H.ne, H.sliced, H.chart.of_le (by decide), H.scale.of_le (by decide),
    H.metric.of_le (by decide)⟩

section

variable (H : LensAt k φ ℓ g y)
include H

theorem det : (mat (g (φ y))).det ≠ 0 :=
  (pull_det_ne_iff.mp H.sliced.det_ne).1

theorem jac : (jacmat φ y).det ≠ 0 := by
  have hj := (pull_det_ne_iff.mp H.sliced.det_ne).2
  rw [lensJ, det_smul] at hj
  exact (mul_ne_zero_iff.mp hj).2

theorem good : Reduced.Good (lensU φ ℓ g y) :=
  good_encode H.sliced

theorem chart_weaken : ContDiffAt ℝ k φ y := H.chart.of_le le_self_add

theorem j_cd : ContDiffAt ℝ k (lensJ φ ℓ) y :=
  H.scale.neg.exp.smul (H.chart.jacmat le_rfl)

theorem sigma_cd : ContDiffAt ℝ k (fun z => 2 * ℓ z) y :=
  contDiffAt_const.mul H.scale

theorem u_cd : ContDiffAt ℝ k (lensU φ ℓ g) y :=
  codeFiber_cd H.j_cd (H.metric.comp y H.chart_weaken) H.sliced

theorem v_cd {h} (hh : ContDiffAt ℝ k h (φ y)) :
    ContDiffAt ℝ k (fun z => lensL φ ℓ g z *ᵥ h (φ z)) y :=
  (coatMat_cd H.j_cd (H.metric.comp y H.chart_weaken) H.sliced).matrix_mulVec
    (hh.comp y H.chart_weaken)

theorem ev_ne : ∀ᶠ z in 𝓝 y, φ z ≠ 0 :=
  H.chart.continuousAt.eventually (eventually_ne_nhds H.ne)

theorem ev_sliced :
    ∀ᶠ z in 𝓝 y, Sliced (pull (mat (g (φ z))) (lensJ φ ℓ z)) :=
  (((mat.continuous.tendsto _).comp (H.metric.continuousAt.tendsto.comp
    H.chart.continuousAt.tendsto)).pull H.j_cd.continuousAt.tendsto).eventually_sliced H.sliced
      (Eventually.of_forall fun _ => (isSymm_mat _).pull _)

theorem phys_eq :
    (fun z => phys (2 * ℓ z) (lensU φ ℓ g z)) =ᶠ[𝓝 y]
      (fun z => pullMat (jacmat φ z) *ᵥ g (φ z)) := by
  filter_upwards [H.ev_sliced] with z hz
  apply mat_injective
  rw [mat_pullMat, mat_phys_lensU hz, pull]

theorem vary_eq (h : Fabric) :
    (fun z => vary (2 * ℓ z) (lensU φ ℓ g z) (lensL φ ℓ g z *ᵥ h (φ z))) =ᶠ[𝓝 y]
      (fun z => pullMat (jacmat φ z) *ᵥ h (φ z)) := by
  filter_upwards [H.ev_sliced] with z hz
  apply mat_injective
  rw [mat_pullMat, vary, map_smul, lensU, lensL, theta, Real.exp_add, mul_smul,
    ← fderiv_decode, decode_coatMat hz, unscale_pull_lensJ, pull]

end

theorem ev (H : LensAt 1 φ ℓ g y) : ∀ᶠ z in 𝓝 y, LensAt 1 φ ℓ g z := by
  filter_upwards [H.ev_ne, H.ev_sliced, H.chart.eventually (by decide), H.scale.eventually
    (by decide), H.chart.continuousAt.eventually (H.metric.eventually (by decide))]
  exact fun _ h hs hc hl hg => ⟨h,hs,hc,hl,hg⟩

theorem s_cd (H : LensAt 2 φ ℓ g y) {d a} (hd : ContDiffAt ℝ 1 d (φ y))
    (ha : ContDiffAt ℝ 1 a (φ y)) : ContDiffAt ℝ 1 (lensS φ d a) y := by
  have hφ := H.lower.chart_weaken
  have hs : ContDiffAt ℝ 1 (settings d a) (φ y) :=
    ((contDiffAt_rad H.ne).inv (rne H.ne)).smul (ha.prodMk (hd.prodMk contDiffAt_const))
  exact (pullS_cd (H.lower.chart.jacmat le_rfl) (hess_cd H.chart (by decide))
    (hs.comp y hφ) H.jac).congr_of_eventuallyEq
      (H.ev_ne.mono fun _ hz => settings_phy hz d a)

/-! ## First-order equations -/

theorem C_rule [ReducedAPI] (H : LensAt 1 φ ℓ g y) (d a w) :
    C (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y) =
      lensCov φ (gau d g + a) y := by
  have he : (lensParam φ ℓ d a w y).1.1 = pullSettings φ (settings d a) y :=
    settings_phy H.ne d a
  rw [C_phys he rfl (H.sigma_cd.differentiableAt one_ne_zero)
      (H.u_cd.differentiableAt one_ne_zero) H.good, cov_phy]
  dsimp only
  rw [gau_phy H.ne (H.metric.differentiableAt one_ne_zero)]
  have hm : Coord.IsMetricAt 1 (fun z => mat (g z)) (φ y) :=
    ⟨mat.contDiff.contDiffAt.comp _ H.metric, Eventually.of_forall fun _ => isSymm_mat _, H.det⟩
  rw [← C_pull H.chart H.jac hm]
  apply PDE.Ein.C_congr .rfl
  exact H.ev_sliced.mono fun _ hz => mat_phys_lensU hz

theorem B_phys {p : Param} {s : Settings} (he : p.1.1 = s) (σ u c) :
    B (p,u) c = Bfun s (phys σ u) c := by
  simp only [B_apply, Bfun, he, phys, dewitt_smul (Real.exp_pos _).ne', map_smul,
    PDE.Ein.feed_smul (Real.exp_pos _)]

theorem B_rule [ReducedAPI] (H : LensAt 1 φ ℓ g y) (d a w) {c}
    (hc : ContDiffAt ℝ 1 c (φ y)) :
    B (lensParam φ ℓ d a w y, lensU φ ℓ g y) (j1 (lensCov φ c) y) =
      lensStress φ (cut d g c) y := by
  have he : (lensParam φ ℓ d a w y).1.1 = pullSettings φ (settings d a) y :=
    settings_phy H.ne d a
  have hp := H.phys_eq.self_of_nhds
  dsimp only at hp
  rw [B_phys he (2 * ℓ y), hp, cov_phy, stress_phy H.ne,
    cut_phy H.ne g d a hc]
  simp only [Bfun, pullSettings, j1, mat_pullMat]
  rw [← pull,
    correction_pull H.chart H.jac (isSymm_mat _) H.det
      ((cPhy_cd H.ne hc).differentiableAt one_ne_zero),
    pull, ten_pull_cov, dewitt_pullMat H.jac, mulVec_smul]

theorem jac_density (r : ℝ) (hr : r ≠ 0) (J : M) (v : X4) :
    |(r⁻¹ • J).det| • ((r⁻¹ • J)⁻¹ *ᵥ (r ^ 3 • v)) =
      |J.det| • (J⁻¹ *ᵥ v) := by
  rw [abs_det, Coord.inv_smul, inv_inv, smul_mulVec, mulVec_smul, ← mul_smul r,
    ← mul_smul]
  congr 1
  field_simp

theorem D_rule [CovarianceAPI] (H : LensAt 1 φ ℓ g y) (d a w) {f}
    (hf : ContDiffAt ℝ 1 f (φ y)) :
    D (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y) (j1 (lensStress φ f) y) =
      |(lensX φ y).det| • ((lensX φ y)⁻¹ *ᵥ divert g f (φ y)) := by
  have hs : lensStress φ f =ᶠ[𝓝 y] (fun z => weigh (jacmat φ z) *ᵥ sPhy f (φ z)) :=
    H.ev_ne.mono fun _ hz => stress_phy hz _
  rw [D_phys (H.u_cd.differentiableAt one_ne_zero)
      (H.sigma_cd.differentiableAt one_ne_zero) rfl, j1_congr H.phys_eq, j1_congr hs,
    divert_phy H.ne _ hf, lensX, jac_density _ (rne H.ne)]
  exact dvg_pullMat H.chart H.jac H.metric H.det (sPhy_cd H.ne hf)

/-! ## Second-order equations -/

theorem grav_rule [CovarianceAPI] (H : LensAt 2 φ ℓ g y) :
    lensStress φ (grav g) y =
      ein 0 (j2 (fun z => phys (2 * ℓ z) (lensU φ ℓ g z)) y) := by
  rw [j2_congr H.phys_eq, stress_phy H.ne, grav_phy H.ne]
  exact (ein_pullMat H.chart H.jac H.metric H.det 0).symm

theorem gravLin_rule [CovarianceAPI] (H : LensAt 2 φ ℓ g y)
    {h} (hh : ContDiffAt ℝ 2 h (φ y)) :
    lensStress φ (gravLin g h) y =
      fderiv ℝ (ein 0) (j2 (fun z => phys (2 * ℓ z) (lensU φ ℓ g z)) y)
        (j2 (fun z => vary (2 * ℓ z) (lensU φ ℓ g z) (lensL φ ℓ g z *ᵥ h (φ z))) y) := by
  rw [j2_congr H.phys_eq, j2_congr (H.vary_eq h), stress_phy H.ne, gravLin_phy H.ne H.det]
  symm
  exact ein_lin_overlap (s := Set.univ) H.chart H.jac H.metric
    (pullMat_jac_cd H.chart H.metric) H.det
    (by simp) (fun _ _ => rfl) hh (pullMat_jac_cd H.chart hh) (fun _ _ => rfl) 0

theorem param_eq (φ ℓ d a w y) :
    lensParam φ ℓ d a w =ᶠ[𝓝 y]
      params (lensS φ d a) (fun z => 2 * ℓ z) (lensStress φ w) 0 :=
  .rfl

theorem feed_out (H : LensAt k φ ℓ g y) (v w)
    (he : normE (lensU φ ℓ g y) *ᵥ v = stressMat (lensX φ y) *ᵥ w) :
    v = lensM φ ℓ g y *ᵥ w := by
  rw [lensM, feedMat, ← mulVec_mulVec, ← he, inv_mv H.good.normE_det]

theorem gau_cd (H : LensAt 2 φ ℓ g y) {d} (hd : ContDiffAt ℝ 1 d (φ y)) :
    ContDiffAt ℝ 1 (gau d g) (φ y) :=
  contDiffAt_gau H.ne H.det hd H.metric

theorem resid_rule [ReducedAPI] [CovarianceAPI] (H : LensAt 2 φ ℓ g y)
    {d a} (hd : ContDiffAt ℝ 1 d (φ y)) (ha : ContDiffAt ℝ 1 a (φ y)) (w) :
    form.resid (lensParam φ ℓ d a w y, j2 (lensU φ ℓ g) y) =
      lensM φ ℓ g y *ᵥ (res d a g (φ y) - w (φ y)) := by
  have hc : constraint (lensParam φ ℓ d a w) (lensU φ ℓ g) =ᶠ[𝓝 y]
      lensCov φ (gau d g + a) :=
    H.lower.ev.mono fun _ hz => hz.C_rule d a w
  apply H.feed_out
  rw [ward (param_eq ..) (H.s_cd hd ha) H.sigma_cd H.u_cd H.good, j1_congr hc,
    H.lower.B_rule (c := gau d g + a) _ _ _ ((H.gau_cd hd).add ha), ← H.grav_rule,
    res, Pi.add_apply, mulVec_sub, mulVec_add]
  rfl

theorem C_zero [ReducedAPI] (H : LensAt 1 φ ℓ g y) (d w) :
    C (lensParam φ ℓ d (-gau d g) w y, j1 (lensU φ ℓ g) y) = 0 := by
  rw [H.C_rule, add_neg_cancel, lensCov, Pi.zero_apply, mulVec_zero]

theorem resid_zero [ReducedAPI] [CovarianceAPI] (H : LensAt 2 φ ℓ g y)
    {d} (hd : ContDiffAt ℝ 1 d (φ y)) :
    form.resid (lensParam φ ℓ d (-gau d g) (grav g) y, j2 (lensU φ ℓ g) y) = 0 := by
  rw [H.resid_rule (a := -gau d g) hd (H.gau_cd hd).neg, res, add_neg_cancel,
    (cut_linear _ _).zero, add_zero, sub_self, mulVec_zero]

/-! ## Differentiating the constraint -/

open Function (uncurry)

theorem coat_eq {J : M} {g} (hg : Sliced (pull (mat g) J)) (v) :
    fderiv ℝ (uncurry codeFiber) (J,g) (0,v) = coatMat J g *ᵥ v := by
  have hd : DifferentiableAt ℝ (uncurry codeFiber) (J,g) :=
    (codeFiber_cd (n := 1) (x := (J,g))
      contDiffAt_fst contDiffAt_snd hg).differentiableAt one_ne_zero
  have e := (hd.hasFDerivAt.comp g
    ((hasFDerivAt_const J g).prodMk (hasFDerivAt_id g))).fderiv
  rw [coatMat_mulVec]
  exact DFunLike.congr_fun e.symm v

theorem vary_rj {h} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    Varies (fun t : ℝ => rj1 (g + t • h) x) (rj1 g x) (rj1 h x) := by
  have v := Varies.j1_line_of_eventuallyEq (r := fun t => g + t • h) hg hh (fun _ => .rfl)
  exact v.fst.prodMk (v.snd.const_smul (rad x))

theorem vary_gau (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : DifferentiableAt ℝ g x)
    {h} (hh : DifferentiableAt ℝ h x) (d) :
    Varies (fun t : ℝ => gau d (g + t • h) x) (gau d g x) (lin d g h x) := by
  simp only [gau, lin, puncture_eq _ hx]
  apply (vary_rj hg hh).map
  exact (gaugeFiber_cd (n := 1) (x := rj1 g x)
    contDiffAt_const contDiffAt_id hs).differentiableAt one_ne_zero

section

variable (H : LensAt 1 φ ℓ g y) {h : Fabric} (hh : ContDiffAt ℝ 1 h (φ y))
include H hh

theorem vary_u :
    Varies (fun t : ℝ => j1 (lensU φ ℓ (g + t • h)) y) (j1 (lensU φ ℓ g) y)
      (j1 (fun z => lensL φ ℓ g z *ᵥ h (φ z)) y) := by
  let P (f : Fabric) (z) := (lensJ φ ℓ z, f (φ z))
  have hp (f) (hf : ContDiffAt ℝ 1 f (φ y)) : DifferentiableAt ℝ (P f) y :=
    (H.j_cd.prodMk (hf.comp y H.chart_weaken)).differentiableAt one_ne_zero
  have hv : DifferentiableAt ℝ (fun z => ((0 : M), h (φ z))) y :=
    (contDiffAt_const.prodMk (hh.comp y H.chart_weaken)).differentiableAt one_ne_zero
  have v := Varies.j1_line_of_eventuallyEq (r := fun t => P (g + t • h))
    (hp g H.metric) hv (fun t => Eventually.of_forall fun _ => Prod.ext (by simp [P]) rfl)
  have h₂ : ContDiffAt ℝ 2 (uncurry codeFiber) (P g y) :=
    codeFiber_cd contDiffAt_fst contDiffAt_snd H.sliced
  refine (v.j1_map (.of_forall fun t => hp _ (H.metric.add (hh.const_smul t)))
    (hp g H.metric) hv h₂).change_deriv ?_
  exact j1_congr (H.ev_sliced.mono fun _ hz => coat_eq hz _)

theorem ev_variation : ∀ᶠ t : ℝ in 𝓝 0, LensAt 1 φ ℓ (g + t • h) y :=
  have v := (Varies.line (g (φ y)) (h (φ y))).clm mat
  ((v.tendsto.pull tendsto_const_nhds).eventually_sliced H.sliced
    (Eventually.of_forall fun _ => (isSymm_mat _).pull _)).mono fun t ht =>
      ⟨H.ne, ht, H.chart, H.scale, H.metric.add (hh.const_smul t)⟩

theorem dC_rule [ReducedAPI] (d a w) :
    fderiv ℝ C (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y)
        (0, j1 (fun z => lensL φ ℓ g z *ᵥ h (φ z)) y) =
      lensCov φ (lin d g h) y := by
  have hz : DifferentiableAt ℝ C (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y) := by
    apply ContDiffAt.differentiableAt _ one_ne_zero
    exact C_cd contDiffAt_id H.good
  have v := ((Varies.const _).prodMk (H.vary_u hh)).map hz
  have b := (vary_gau H.ne H.det (H.metric.differentiableAt one_ne_zero)
    (hh.differentiableAt one_ne_zero) d).add (Varies.const (a (φ y)))
  rw [add_zero] at b
  have e := b.clm (lensX φ y)ᵀ.mulVecLin.toContinuousLinearMap
  exact v.unique (e.congr ((H.ev_variation hh).mono fun _ h => (h.C_rule d a w).symm))

end

/-! ## Linearization at calibration -/

theorem band_rule [ReducedAPI] [CovarianceAPI] (H : LensAt 2 φ ℓ g y)
    {d} (hd : ContDiffAt ℝ 1 d (φ y)) {h} (hh : ContDiffAt ℝ 2 h (φ y)) :
    (form.lin (lensParam φ ℓ d (-gau d g) (grav g) y, j2 (lensU φ ℓ g) y)).resid
        (j2 (fun z => lensL φ ℓ g z *ᵥ h (φ z)) y) =
      lensM φ ℓ g y *ᵥ band d g h (φ y) := by
  apply H.feed_out
  let p := lensParam φ ℓ d (-gau d g) (grav g)
  let u := lensU φ ℓ g
  let v (z) := lensL φ ℓ g z *ᵥ h (φ z)
  have hp : p =ᶠ[𝓝 y] _ := param_eq ..
  have hq : 0 =ᶠ[𝓝 y] params 0 0 0 0 := by rw [params_zero]
  have hs : ContDiffAt ℝ 1 (-gau d g) (φ y) := (H.gau_cd hd).neg
  have hlin := contDiffAt_lin (k := 1) H.ne H.det hd H.metric hh
  have hb := H.lower.B_rule d (-gau d g) (grav g) hlin
  have jc : j1 (constraint p u) y = 0 := by
    have he : constraint p u =ᶠ[𝓝 y] 0 :=
      H.lower.ev.mono fun _ hz => hz.C_zero d (grav g)
    rw [j1_congr he]
    simpa only [zero_smul] using j1_smul 0 (constraint p u) y
  have he : dConstraint p u 0 v =ᶠ[𝓝 y] lensCov φ (lin d g h) := by
    have hh₁ : ContDiffAt ℝ 1 h (φ y) := hh.of_le (by decide)
    filter_upwards [H.lower.ev, H.chart.continuousAt.eventually (hh₁.eventually (by decide))]
    exact fun _ hz hw => hz.dC_rule hw d (-gau d g) (grav g)
  dsimp only [p,u,v] at hp jc he
  have e := dWard hp (H.s_cd hd hs) H.sigma_cd H.u_cd H.good hq contDiffAt_const (H.v_cd hh)
  rw [H.resid_zero hd, mulVec_zero, zero_add, jc, map_zero, zero_add,
    j1_congr he, hb, ← H.gravLin_rule hh, Pi.zero_apply, Pi.zero_apply, sub_zero] at e
  have hg : Reduced.Good (p y, j2 u y).2.1.1 := H.good
  rw [lin_resid hg, e, band, Pi.add_apply, mulVec_add]
  rfl

end LensAt

public theorem makeCovAPI [ReducedAPI] [CovarianceAPI] : CovAPI where
  lens_C := LensAt.C_rule
  lens_B := LensAt.B_rule
  lens_D := LensAt.D_rule
  lens_resid := LensAt.resid_rule
  lens_dC H d a w _ hh := H.dC_rule hh d a w
  lens_C_zero := LensAt.C_zero
  lens_resid_zero := LensAt.resid_zero
  lens_band := LensAt.band_rule
  lens_grav := LensAt.grav_rule
  lens_gravLin := LensAt.gravLin_rule
  lens_putAt hk hs hg :=
    ⟨putAt_ne _ _, hs, (contDiff_putAt _).contDiffAt.of_le (add_le_add_left hk 1),
      (contDiff_apply ℝ ℝ 0).contDiffAt, hg⟩

/-! ## Principal part -/

section Principal

variable {φ : VField} {h : Fabric} {L : X4 → N} {x y : X4}

/-- Test any Hessian with zero lower jets. -/
theorem test_hessian (hh : ContDiffAt ℝ 2 h x) :
    ∃ k : Fabric, ContDiffAt ℝ 2 k x ∧ k x = 0 ∧ fderiv ℝ k x = 0 ∧
      fderiv ℝ (fderiv ℝ k) x = fderiv ℝ (fderiv ℝ h) x := by
  let d := fderiv ℝ h x
  let c := h x - d x
  let k (z) := h z - d z - c
  have e : fderiv ℝ k =ᶠ[𝓝 x] fun z => fderiv ℝ h z - d := by
    filter_upwards [hh.eventually (by decide)] with z hz
    exact (((hz.differentiableAt (by decide)).hasFDerivAt.sub
      d.hasFDerivAt).sub_const c).fderiv
  refine ⟨k, (hh.sub d.contDiff.contDiffAt).sub contDiffAt_const, sub_self c,
    e.self_of_nhds.trans (sub_self d), ?_⟩
  rw [e.fderiv_eq, fderiv_sub_const]

theorem comp_top (hφ : ContDiffAt ℝ 2 φ y) (hh : ContDiffAt ℝ 2 h (φ y))
    (hz : fderiv ℝ h (φ y) = 0) (i j) :
    hess (h ∘ φ) y i j =
      fderiv ℝ (fderiv ℝ h) (φ y) (pd i φ y) (pd j φ y) := by
  have e : pd j (h ∘ φ) =ᶠ[𝓝 y] fun z => (fderiv ℝ h ∘ φ) z (pd j φ z) := by
    filter_upwards [hφ.eventually (by decide),
      hφ.continuousAt.eventually (hh.eventually (by decide))] with z hz hz'
    exact pd_comp (hz'.differentiableAt (by decide)) (hz.differentiableAt (by decide))
  have dφ := hφ.differentiableAt (by decide)
  have d2φ := (hφ.pd j (m := 1) (by decide)).differentiableAt (by decide)
  have d2h := (hh.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  rw [hess, e.pd_eq, pd_clm_apply (d2h.comp y dφ) d2φ, pd_comp d2h dφ,
    Function.comp_apply, hz, _root_.zero_apply, add_zero]

theorem mulVec_top (hL : ContDiffAt ℝ 2 L x) (hh : ContDiffAt ℝ 2 h x)
    (h0 : h x = 0) (h1 : ∀ i, pd i h x = 0) :
    j2 (fun z => L z *ᵥ h z) x = (0, fun i j => L x *ᵥ hess h x i j) := by
  have dL := hL.differentiableAt (by decide)
  have dh := hh.differentiableAt (by decide)
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change L x *ᵥ h x = 0
    rw [h0, mulVec_zero]
  · change pd i _ x = 0
    rw [pd_matrix_mulVec dL dh, h0, h1, mulVec_zero, mulVec_zero, add_zero]
  · have e : pd j (fun z => L z *ᵥ h z) =ᶠ[𝓝 x]
        fun z => pd j L z *ᵥ h z + L z *ᵥ pd j h z := by
      filter_upwards [hL.eventually (by decide), hh.eventually (by decide)] with z hz hz'
      exact pd_matrix_mulVec (hz.differentiableAt (by decide)) (hz'.differentiableAt (by decide))
    have d2L := (hL.pd j (m := 1) (by decide)).differentiableAt (by decide)
    have d2h := (hh.pd j (m := 1) (by decide)).differentiableAt (by decide)
    change pd i _ x = _
    rw [e.pd_eq, pd_fun_add (d2L.matrix_mulVec dh) (dL.matrix_mulVec d2h),
      pd_matrix_mulVec d2L dh, pd_matrix_mulVec dL d2h]
    simp only [h0, h1, mulVec_zero, zero_add, hess]

theorem resid_top (hφ : ContDiffAt ℝ 2 φ y) (hL : ContDiffAt ℝ 2 L y)
    (hh : ContDiffAt ℝ 2 h (φ y)) (h0 : h (φ y) = 0) (h1 : fderiv ℝ h (φ y) = 0)
    (l : LC SymIx ℝ) :
    l.resid (j2 (fun z => L z *ᵥ (h ∘ φ) z) y) =
      -(L y *ᵥ boxJet l.a (fun i j => fderiv ℝ (fderiv ℝ h) (φ y) (pd i φ y) (pd j φ y))) := by
  have hp (i) : pd i (h ∘ φ) y = 0 := by
    rw [pd_comp (hh.differentiableAt (by decide)) (hφ.differentiableAt (by decide)),
        h1, _root_.zero_apply]
  have hz : l.lower 0 = 0 := by simp [LC.lower]
  rw [mulVec_top hL (hh.comp y hφ) h0 hp]
  simp only [LC.resid, hz, add_zero, boxJet, mulVec_sum, mulVec_smul, comp_top hφ hh h1]

theorem bandPrin_test (hh : ContDiffAt ℝ 2 h x)
    {k} (hk : ContDiffAt ℝ 2 k x)
    (he : fderiv ℝ (fderiv ℝ k) x = fderiv ℝ (fderiv ℝ h) x)
    (g : Fabric) (hx : x ≠ 0) :
    bandPrin (fun _ => g x) k x = bandPrin g h x := by
  have e : hess k x = hess h x := funext fun i => funext fun j => by
    rw [hess, hess, pd_pd_eq hh, pd_pd_eq hk, he]
  simp only [bandPrin, Pi.add_apply, gravPrin, puncture_eq _ hx,
    rj2, scaleJet2, j2, e]

open Outward.Exact (band_zero)

/-- The principal equation in chart coordinates. Needs no derivatives of `g`. -/
public theorem out_bandPrin [CovAPI] {g h b y} (hg : Sliced (gout b g y))
    (hc : ContDiffAt ℝ 2 h (putAt b y)) :
    outM b g y *ᵥ bandPrin g h (putAt b y) =
      -(outL b g y *ᵥ boxJet (outA b g y) (fun i j =>
        fderiv ℝ (fderiv ℝ h) (putAt b y) (pd i (putAt b) y) (pd j (putAt b) y))) := by
  obtain ⟨k, hk, h0, h1, he⟩ := test_hessian hc
  have hk0 : rj1 k (putAt b y) = 0 := by
    have hd : grad k (putAt b y) = 0 := funext fun i => by
      change pd _ _ _ = 0
      rw [pd, h1, _root_.zero_apply]
    simp [rj1, scaleJet1, j1, h0, hd]
  let u : Fabric := fun _ => g (putAt b y)
  have hu : ContDiffAt ℝ 2 u (putAt b y) := contDiffAt_const
  have hd : ContDiffAt ℝ 1 (0 : VField) (putAt b y) := contDiffAt_const
  have hs : Sliced (gout b u y) := hg
  have hφ := (contDiff_putAt b).contDiffAt (x := y) |>.of_le (show 2 ≤ ∞ by decide)
  have hL := contDiffAt_outL (by decide) hs hu
  have hx := putAt_ne b y
  have t := resid_top hφ hL hk h0 h1 (outP b u 0 y)
  simp only [Function.comp_apply, he] at t
  rw [out_band hs hu hd hk, band_zero hx (met_det_of_sliced hs) hd hu hk hk0,
      bandPrin_test hc hk he g hx] at t
  exact t

end Principal

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.makeCovAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
