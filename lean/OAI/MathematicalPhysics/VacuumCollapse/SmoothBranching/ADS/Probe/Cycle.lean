module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# The probe ray and gauge

Tracing the empty null ray in the calibration argument (cf. ADS). We use the folded path down to the wall, but
need smoothness of it only in the open disk; a cutoff at a small
negative power of the frequency will remove the bounce.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction Ultra.JPrice
open Delay WGeo _root_.Set _root_.Filter _root_.Matrix
open scoped Real _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable (Z : Tw)

/-- On the unfolded cylinder. -/
def point (t : ℝ) : ESU := (t, (ray Z t).1)

def vector := vecT 1 (dir (momentum Z))

/-- The ray in disk coordinates; time coordinate included. -/
def center (t : ℝ) : V 4 := foldDisk (point Z t)

def depth (t : ℝ) : ℝ := defZ (center Z t)

/-- Velocity, either convention suffices at the mirror itself. -/
def vel (t : ℝ) : V 4 := foldFrame (point Z t) *ᵥ vector Z

lemma center_tube (t) : center Z t ∈ tube := foldDisk_mem _
lemma center_time (t) : center Z t 0 = t := foldDisk_time _

lemma depth_eq (t) : depth Z t = |ESU.z (point Z t)| := by
  unfold depth center foldDisk
  split_ifs with h
  · rw [DiskChart.z_stereo (DiskChart.source h), abs_of_nonneg h]
  · have h' : ESU.z (point Z t) < 0 := not_le.mp h
    rw [DiskChart.z_stereo (DiskChart.source (by
      rw [ESU.z_mirror]; exact neg_nonneg.mpr h'.le)), ESU.z_mirror, abs_of_neg h']

private lemma injective (p : ESU) : Function.Injective (mderiv ESU ESU.incl p) := by
  intro a b h
  rw [ESU.mderiv_incl, ESU.mderiv_incl, Prod.mk.injEq] at h
  calc
    a = vecT (a 0) (space a) := (vecT_space _).symm
    _ = b := by rw [h.1, sph.frame_injective p.2 h.2, vecT_space]

variable [RaysAPI] {Z} (hZ : Valid Z)
include hZ

lemma point_cd (t) : CdAt line ESU ∞ (point Z) t :=
  ESU.cdAt_iff_cm_incl.mpr <| (cmAt_iff_contDiffAt line).mpr <|
    contDiffAt_id.prodMk ((cd_ray hZ t).comp t (contDiffAt_const.prodMk contDiffAt_id)).fst

lemma center_cont : Continuous (center Z) :=
  continuous_foldDisk.comp <| Cd.continuous (point_cd hZ)

lemma depth_cont : Continuous (depth Z) := by
  simp only [funext (depth_eq Z)]
  exact ((ESU.cm_z (k := ∞)).continuous.comp (Cd.continuous (point_cd hZ))).abs

private lemma tangent (t : ℝ) :
    jac line ESU (point Z) t *ᵥ 1 = ESU.frame (point Z t) *ᵥ vector Z := by
  have e (r) :
      (point Z r).2 = S3.exp (r • dir (momentum Z)) * (point Z 0).2 := by
    have he := ((hZ.onRay 0).shift r).eq
    rw [zero_add] at he
    change (ray Z r).1 = _
    rw [he, rRound]
    change S3.polar r (sph.toSph (momentum Z)) * (point Z 0).2 = _
    have ei : (sph.toSph (momentum Z)).1 = dir (momentum Z) :=
      sph.incl_toSph (hZ.onRay 0).ne
    rw [S3.polar_exp, ei]
  apply injective (point Z t)
  rw [← mderiv_comp (M := line) (p := point Z) t (ESU.cm_incl _) ((point_cd hZ t).of_le (by decide)),
    mderiv_eq_fderiv,
    linChart_symm_line, ESU.mderiv_incl_fr, vector, vecT_zero, space_vecT]
  change deriv (fun r => (r, (point Z r).2.1)) t = _
  rw [show (fun r => (r, (point Z r).2.1)) =
    (fun r => (r, (S3.exp (r • dir (momentum Z)) * (point Z 0).2).1)) from
      funext fun r => by rw [e r], e t]
  -- compute in the isometric embedding of sphere
  exact ((hasDerivAt_id' t).prodMk (S3.hasDerivAt_exp_mul ..)).deriv

/- Work with two overlapping branches; each is regular on a neighborhood
of its closed half of the cycle. -/

private def branch (Z : Tw) (b : Bool) : ℝ → ESU :=
  match b with
  | false => point Z
  | true => ESU.mirror ∘ point Z

private def incident (Z : Tw) (b : Bool) (t : ℝ) :=
  match b with
  | false => vector Z
  | true => ESU.mirrorRot (point Z t) *ᵥ vector Z

variable (b : Bool)

private lemma branchCd (t) : CdAt line ESU ∞ (branch Z b) t := by
  cases b
  · exact point_cd hZ t
  · exact (ESU.cd_mirror _).comp _ (point_cd hZ _)

private lemma incidentCd (t) : ContDiffAt ℝ ∞ (incident Z b) t := by
  cases b
  · exact contDiffAt_const
  · exact ((cmAt_iff_contDiffAt line).mp
      ((ESU.cm_mirrorRot _).comp _ (point_cd hZ _))).matrix_mulVec contDiffAt_const

private lemma branch_tangent (t) :
    jac line ESU (branch Z b) t *ᵥ 1 = ESU.frame (branch Z b t) *ᵥ incident Z b t := by
  cases b
  · exact tangent hZ t
  · rw [branch, incident, jac_comp _ (ESU.cd_mirror _) ((point_cd hZ t).of_le (by decide)),
      ← mulVec_mulVec, tangent hZ, mulVec_mulVec, ESU.jac_mirror, ← mulVec_mulVec]
    rfl

private def streak (Z : Tw) (b : Bool) := ESU.stereo ∘ branch Z b
private def lineOf (Z : Tw) (b : Bool) (t) := diskFrame (streak Z b t) *ᵥ incident Z b t

private lemma streak_cd {t} (ht : 0 ≤ ESU.z (branch Z b t)) : ContDiffAt ℝ ∞ (streak Z b) t :=
  (cdAt_iff_contDiffAt line (flat 4)).mp
    ((ESU.isChart_stereo.cdAt (DiskChart.source ht)).comp _ (branchCd hZ b t))

private lemma line_cd {t} (ht : 0 ≤ ESU.z (branch Z b t)) : ContDiffAt ℝ ∞ (lineOf Z b) t :=
  (cd_diskFrame.comp_contDiffAt _ (streak_cd hZ b ht)).matrix_mulVec (incidentCd hZ b t)

private lemma streak_deriv {t} (ht : 0 ≤ ESU.z (branch Z b t)) :
    HasDerivAt (streak Z b) (lineOf Z b t) t := by
  have ha := DiskChart.source ht
  have e : deriv (streak Z b) t = jac line (flat 4) (streak Z b) t *ᵥ 1 := by
    rw [jac_mulVec_flat, mderiv_eq_fderiv, linChart_symm_line]; rfl
  have e' : deriv (streak Z b) t = lineOf Z b t := by
    rw [e, streak, jac_comp _ (ESU.isChart_stereo.cdAt ha)
        ((branchCd hZ b t).of_le (by decide)), ← mulVec_mulVec, branch_tangent hZ,
      mulVec_mulVec, lineOf, streak]
    simp only [diskFrame, Function.comp_apply, ESU.stereo.left_inv ha]
  exact e' ▸ ((streak_cd hZ b ht).differentiableAt (by decide)).hasDerivAt

private def pick (Z : Tw) (t : ℝ) : Bool := if 0 ≤ ESU.z (point Z t) then false else true

omit [RaysAPI] hZ in
private lemma branch_eq (t : ℝ) :
    0 ≤ ESU.z (branch Z (pick Z t) t) ∧
    center Z t = streak Z (pick Z t) t ∧ vel Z t = lineOf Z (pick Z t) t := by
  unfold pick center vel foldDisk foldFrame
  split_ifs with h
  · exact ⟨h, rfl, rfl⟩
  · refine ⟨?_, rfl, ?_⟩
    · rw [branch, Function.comp_apply, ESU.z_mirror]
      exact neg_nonneg.mpr (not_le.mp h).le
    · rw [← mulVec_mulVec]
      rfl

private lemma stable {t} (ht : 0 < depth Z t) :
    center Z =ᶠ[𝓝 t] streak Z (pick Z t) ∧ vel Z =ᶠ[𝓝 t] lineOf Z (pick Z t) := by
  have h := (ESU.cm_z (k := ∞) (point Z t)).continuousAt.comp (point_cd hZ t).continuousAt
  rw [depth_eq, abs_pos] at ht
  have hs : ∀ᶠ u in 𝓝 t, pick Z u = pick Z t := by
    unfold pick
    rcases lt_or_gt_of_ne ht with h'|h'
    · filter_upwards [h.eventually (gt_mem_nhds h')] with u hu using
        (ite_eq_right hu.not_ge).trans (ite_eq_right h'.not_ge).symm
    · filter_upwards [h.eventually (lt_mem_nhds h')] with u hu using
        (ite_eq_left hu.le).trans (ite_eq_left h'.le).symm
  unfold EventuallyEq
  rw [← eventually_and]
  filter_upwards [hs] with u hu
  rw [← hu]; exact (branch_eq _).2

lemma center_cd {t} (ht : 0 < depth Z t) : ContDiffAt ℝ ∞ (center Z) t :=
  (streak_cd hZ _ (branch_eq _).1).congr_of_eventuallyEq (stable hZ ht).1

lemma vel_cd {t} (ht : 0 < depth Z t) : ContDiffAt ℝ ∞ (vel Z) t :=
  (line_cd hZ _ (branch_eq _).1).congr_of_eventuallyEq (stable hZ ht).2

lemma center_deriv {t} (ht : 0 < depth Z t) : HasDerivAt (center Z) (vel Z t) t := by
  rw [(branch_eq _).2.2]
  exact (streak_deriv hZ _ (branch_eq _).1).congr_of_eventuallyEq (stable hZ ht).1

lemma vel_time {t} (ht : 0 < depth Z t) : vel Z t 0 = 1 :=
  (hasDerivAt_pi.mp (center_deriv hZ ht) 0).unique
    ((hasDerivAt_id' _).congr_of_eventuallyEq (.of_forall (center_time _)))

lemma point_period (t : ℝ) : point Z (t + 2*π) = ESU.shift (2*π) (point Z t) := by
  unfold point
  rw [((hZ.onRay _).shift _).eq, rRound, S3.polar_two_pi, one_mul]
  rfl

lemma center_period (t : ℝ) : center Z (t + 2*π) = center Z t + tx (2*π) 0 := by
  rw [center, point_period hZ, foldDisk_shift]; rfl

lemma depth_period (t : ℝ) : depth Z (t + 2*π) = depth Z t := by
  rw [depth_eq, depth_eq, point_period hZ]; rfl

lemma vel_period (t : ℝ) : vel Z (t + 2*π) = vel Z t := by
  unfold vel foldFrame
  rw [point_period hZ, ESU.z_shift]
  split_ifs
  · rw [DiskChart.stereo_shift, diskFrame_shift]
  · rw [show ESU.mirror (ESU.shift _ _) = ESU.shift (2*π) (ESU.mirror (point Z t)) from rfl,
      DiskChart.stereo_shift, diskFrame_shift]
    rfl

lemma cycle_bound (k : ℕ) :
    ∃ M, ∀ t ∈ Icc 0 (2*π), ‖vel Z t‖ ≤ M ∧ (0 < depth Z t →
      jnorm k (center Z) t ≤ M ∧ jnorm k (vel Z) t ≤ M) := by
  let s (b : Bool) := Icc 0 (2*π) ∩ {t | 0 ≤ ESU.z (branch Z b t)}
  let cost b t := max (jnorm k (streak Z b) t) (jnorm k (lineOf Z b) t)
  have hb (b) : ∃ M, ∀ t ∈ s b, cost b t ≤ M := by
    have hs : IsCompact (s b) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        ((ESU.cm_z (k := ∞)).continuous.comp (Cd.continuous (branchCd hZ b))))
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    obtain ⟨M, h⟩ := hs.exists_bound_of_continuousOn (f := cost b)
      (fun t ht => ContinuousAt.continuousWithinAt (((streak_cd hZ b ht.2).of_le hk).continuousAt_jnorm.max
        ((line_cd hZ b ht.2).of_le hk).continuousAt_jnorm))
    exact ⟨M, fun t ht => (le_abs_self _).trans (h _ ht)⟩
  choose M h using hb
  refine ⟨max (M false) (M true), fun t ht => ?_⟩
  have inc (b) : M b ≤ max (M false) (M true) := by
    cases b
    · exact le_max_left ..
    · exact le_max_right ..
  have h' := max_le_iff.mp ((h _ t ⟨ht,(branch_eq _).1⟩).trans (inc _))
  constructor
  · rw [(branch_eq _).2.2]
    exact (norm_le_jnorm ..).trans h'.2
  intro hz
  rw [jnorm_congr (stable hZ hz).1, jnorm_congr (stable hZ hz).2]
  exact h'

/-- Null-direction component at the probe. -/
def sound (Z : Tw) (g : Rep) (t : ℝ) :=
  vel Z t ⬝ᵥ (g (center Z t) *ᵥ vel Z t)

omit [RaysAPI] hZ in
lemma sound_eq (Z : Tw) (g : Rep) (t : ℝ) :
    sound Z g t = vector Z ⬝ᵥ (doubled g (point Z t) *ᵥ vector Z) := by
  rw [doubled_fold, pull, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

lemma continuous_sound (g : Rep) (h : Continuous (doubled g)) :
    Continuous (sound Z g) := by
  rw [funext (sound_eq Z g)]
  exact continuous_const.dotProduct
    ((h.comp <| Cd.continuous (point_cd hZ)).matrix_mulVec continuous_const)

lemma point_foot (t) : Ray.foot 0 (ray Z 0) t = point Z t := by
  rw [Ray.foot, ← ((hZ.onRay 0).flow t).eq]
  rfl

lemma delay_eq [Ray.FlowTheory] (g : Rep) :
    Ray.delay1 (doubled g) 0 (ray Z 0) =
      rtEnergy Z / 2 * ∫ u in (0:ℝ)..2*π, sound Z g u := by
  rw [Ray.delay1_integral _ _ (hZ.onRay 0).ne]
  simp only [point_foot hZ, zero_add, (hZ.onRay 0).energy, sound_eq]
  rfl

end

/-! ## Gauge matching a compact metric perturbation along the probe ray

We will choose a gauge preserving the wall. It need not preserve FG
gauge. It is periodic up to a time translation; the jump is essential
and will produce the energy factor. At the bounces we cut off the gauge
deformation to avoid any loss of smoothness.
-/

def tau : V 4 := Pi.single 0 1

/-- Generates `X = z•Y + f(t)∂t` with `f' = rate`. -/
structure Gauge where
  Y : V 4 → V 4
  rate : ℝ → ℝ

namespace Gauge

variable (g : Gauge)

structure Good : Prop where
  cd : ContDiff ℝ ∞ g.Y
  cd_rate : ContDiff ℝ ∞ g.rate
  per : Function.Periodic g.Y (tx (2*π) 0)
  per_rate : Function.Periodic g.rate (2*π)

def loss (x) := fderiv ℝ defZ x (g.Y x)

def slip : V 4 → V 4 := defZ • g.Y

def matrix (x) := jacmat g.slip x + g.rate (x 0) • vecMulVec tau tau

/-- Compact Lie derivative of the background.
Does not need values of the primitive itself. -/
def strain : Rep := fun x =>
  let a := bg x * g.matrix x
  fderiv ℝ bg x (g.slip x) + aᵀ + a - (2 * g.loss x) • bg x

lemma strain_zero {x} (h : g.Y =ᶠ[𝓝 x] 0) (hr : g.rate (x 0) = 0) : g.strain x = 0 := by
  have hs : g.slip =ᶠ[𝓝 x] 0 := h.mono fun y hy => by
    rw [slip, Pi.smul_apply', hy]; exact smul_zero _

  have hj : jacmat g.slip x = 0 := by
    ext; rw [jacmat_apply, hs.pd_eq, pd_zero]; rfl
  simp [strain, hs.self_of_nhds, matrix, hj, hr, loss, h.self_of_nhds]

end Gauge

lemma cd_z : ContDiff ℝ ∞ defZ := (cd_iff_contDiff (flat 4) line).mp (cd_defZ _)

lemma cd_inverse : ContDiff ℝ ∞ (fun x => (bg x)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (contDiff_bg ∞).contDiffAt.matrix_inv (sliced_bg x).det_ne

/-- Choose the antisymmetric part so `Aℓ = P(ℓ,ℓ) dt/2`. -/
def aim (p : Mat 4 4) (l : V 4) :=
  (2 : ℝ)⁻¹ • (p + vecMulVec tau (p *ᵥ l) - vecMulVec (p *ᵥ l) tau)

private lemma outer (u v w : V 4) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  ext; exact mul_comm _ _

private lemma aim_symm (p : Mat 4 4) (l : V 4) (hp : p.IsSymm) :
    (aim p l)ᵀ + aim p l = p := by
  simp only [aim, transpose_smul, transpose_sub, transpose_add, hp.eq, transpose_vecMulVec]
  module

private lemma aim_vel (p : Mat 4 4) (l : V 4) (hl : l 0 = 1) :
    aim p l *ᵥ l = ((l ⬝ᵥ (p *ᵥ l)) / 2) • tau := by
  rw [aim, smul_mulVec, sub_mulVec, add_mulVec, outer, outer, tau,
    single_dotProduct, hl, dotProduct_comm _ l]
  module

private lemma outer_cd {f g : ℝ → V 4} {t} (hf : ContDiffAt ℝ ∞ f t)
    (hg : ContDiffAt ℝ ∞ g t) : ContDiffAt ℝ ∞ (fun u => vecMulVec (f u) (g u)) t :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg j)

private lemma bg_tau (x) : bg x *ᵥ tau = -tau := by
  ext i
  by_cases h : i = 0 <;> simp [bg, mulVec_diagonal, tau, h]

lemma cd_time' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : V 4} {f : ℝ → F} (h : ContDiffAt ℝ ∞ f (x 0)) :
    ContDiffAt ℝ ∞ (fun y => f (y 0)) x :=
  h.comp (f := fun y : V 4 => y 0) x (contDiff_apply ℝ ℝ 0).contDiffAt

lemma pd_time' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : V 4} {f : ℝ → F} {v} (h : HasDerivAt f v (x 0)) (i) :
    pd i (fun y : V 4 => f (y 0)) x = tau i • v := by
  rw [show (fun y : V 4 => f (y 0)) = f ∘ fun y => y 0 from rfl,
    pd_comp h.differentiableAt (differentiableAt_apply 0 x), pd_proj,
    h.hasFDerivAt.fderiv, tau, Pi.single_apply]
  simp only [eq_comm (a := (0 : Fin 4))]
  rfl

structure Readable (P : Rep) : Prop where
  cd (x) : x ∈ tube → ContDiffAt ℝ ∞ P x
  symm (x) : x ∈ tube → (P x).IsSymm
  per (x) : x ∈ tube → P (x + tx (2*π) 0) = P x

section
variable (Z : Tw) (k : ℝ) (P : Rep)

/-- Avoid bounces. `k` will be a small positive power of the frequency. -/
def gate (t) := Real.smoothTransition (k * depth Z t - 2)

def swing (t) :=
  (gate Z k t * (depth Z t)⁻¹) •
    ((bg (center Z t))⁻¹ * aim (P (center Z t)) (vel Z t))

def delta : V 4 → V 4 := id - fun x => center Z (x 0)

/-- Gauge designed so its Lie derivative absorbs `P` along the ray. -/
def tour : Gauge where
  Y x := swing Z k P (x 0) *ᵥ delta Z x
  rate t := -gate Z k t * (sound Z P t / 2)

lemma gate_zero {t} (ht : k * depth Z t < 2) : gate Z k t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.le)

lemma tour_Y_zero {x : V 4} (hx : k * depth Z (x 0) < 2) :
    (tour Z k P).Y x = 0 := by
  simp [tour, swing, gate_zero Z k hx]

lemma rate_zero {t} (ht : k * depth Z t < 2) : (tour Z k P).rate t = 0 := by
  simp [tour, gate_zero Z k ht]

variable {Z k P} [RaysAPI] (hZ : Valid Z) (hP : Readable P)

omit [RaysAPI] in
private lemma out {t} (ht : ¬ 0 < depth Z t) : k * depth Z t < 2 := by
  rw [depth_eq] at ht ⊢
  rw [le_antisymm (not_lt.mp ht) (abs_nonneg _), mul_zero]
  norm_num

include hZ

private lemma close {t} (ht : k * depth Z t < 2) :
    ∀ᶠ u in 𝓝 t, k * depth Z u < 2 :=
  ((depth_cont hZ).const_mul k).continuousAt.eventually (gt_mem_nhds ht)

lemma rate_off {t} (ht : k * depth Z t < 2) : (tour Z k P).rate =ᶠ[𝓝 t] 0 :=
  (close hZ ht).mono fun _ hu => rate_zero _ _ _ hu

private lemma close_time {x : V 4} (hx : k * depth Z (x 0) < 2) :
    ∀ᶠ y in 𝓝 x, k * depth Z (y 0) < 2 :=
  (continuous_apply _).continuousAt.eventually (close hZ hx)

lemma tour_off {x : V 4} (hx : k * depth Z (x 0) < 2) : (tour Z k P).Y =ᶠ[𝓝 x] 0 :=
  (close_time hZ hx).mono fun _ hy => tour_Y_zero _ _ _ hy

lemma strain_off {x : V 4} (hx : k * depth Z (x 0) < 2) :
    (tour Z k P).strain =ᶠ[𝓝 x] 0 :=
  (close_time hZ hx).mono fun _ hy =>
    Gauge.strain_zero _ (tour_off hZ hy) (rate_zero _ _ _ hy)

lemma depth_cd {t} (ht : 0 < depth Z t) : ContDiffAt ℝ ∞ (depth Z) t :=
  cd_z.comp_contDiffAt _ (center_cd hZ ht)

private lemma gate_cd {t} (ht : 0 < depth Z t) : ContDiffAt ℝ ∞ (gate Z k) t :=
  Real.smoothTransition.contDiff.comp_contDiffAt _
    ((contDiffAt_const.mul (depth_cd hZ ht)).sub contDiffAt_const)

private lemma gate_per (t) : gate Z k (t + 2*π) = gate Z k t := by
  simp only [gate, depth_period hZ]

private lemma delta_cd {x : V 4} (hx : 0 < depth Z (x 0)) :
    ContDiffAt ℝ ∞ (delta Z) x :=
  contDiffAt_id.sub (cd_time' (center_cd hZ hx))

include hP

private lemma swing_cd {t} (ht : 0 < depth Z t) : ContDiffAt ℝ ∞ (swing Z k P) t := by
  have hc := center_cd hZ ht
  have hp := (hP.cd _ (center_tube Z t)).comp t hc
  have hv := hp.matrix_mulVec (vel_cd hZ ht)
  exact ((gate_cd hZ ht).mul ((depth_cd hZ ht).inv ht.ne')).smul
    ((cd_inverse.comp_contDiffAt _ hc).matrix_mul ((contDiffAt_const (c := (2:ℝ)⁻¹)).smul
      ((hp.add (outer_cd contDiffAt_const hv)).sub (outer_cd hv contDiffAt_const))))

private lemma swing_per (t) : swing Z k P (t + 2*π) = swing Z k P t := by
  simp only [swing, gate_per hZ, depth_period hZ, vel_period hZ, center_period hZ,
    hP.per _ (center_tube _ _), bg, sp_add, sp_tx, add_zero]

lemma tour_good : (tour Z k P).Good where
  cd := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : 0 < depth Z (x 0)
    · exact (cd_time' (swing_cd hZ hP hx)).matrix_mulVec (delta_cd hZ hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (tour_off hZ (out hx))
  cd_rate := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    by_cases ht : 0 < depth Z t
    · have hv := vel_cd hZ ht
      have hp := (hP.cd _ (center_tube Z t)).comp t (center_cd hZ ht)
      have hs : ContDiffAt ℝ ∞ (sound Z P) t := hv.dotProduct (hp.matrix_mulVec hv)
      exact (gate_cd hZ ht).neg.mul (hs.div_const _)
    · exact contDiffAt_const.congr_of_eventuallyEq (rate_off hZ (out ht))
  per x := by
    simp only [tour, Pi.add_apply, tx_zero, swing_per hZ hP, delta, Pi.sub_apply, id_eq,
      center_period hZ, add_sub_add_right_eq_sub]
  per_rate t := by
    simp only [tour, gate_per hZ, sound, vel_period hZ, center_period hZ, hP.per _ (center_tube _ _)]

omit [RaysAPI] hZ hP in
private lemma delta_center (t) : delta Z (center Z t) = 0 := by
  simp [delta, center_time]

omit [RaysAPI] hZ hP in
private lemma Y_center (t) : (tour Z k P).Y (center Z t) = 0 := by
  simp [tour, delta_center]

omit hP in
private lemma pd_delta {t} (ht : 0 < depth Z t) (i) :
    pd i (delta Z) (center Z t) = Pi.single i 1 - tau i • vel Z t := by
  have hc : ContDiffAt ℝ ∞ (center Z) (center Z t 0) :=
    (center_time Z t).symm ▸ center_cd hZ ht
  have hv : HasDerivAt (center Z) (vel Z t) (center Z t 0) := by
    rw [center_time]; exact center_deriv hZ ht
  rw [delta, pd_sub differentiableAt_id ((cd_time' hc).differentiableAt (by decide)),
    pd_id, pd_time' hv]

private lemma pd_slip {t} (ht : 0 < depth Z t) (i) :
    bg (center Z t) *ᵥ pd i (tour Z k P).slip (center Z t) =
      gate Z k t • (aim (P (center Z t)) (vel Z t) *ᵥ pd i (delta Z) (center Z t)) := by
  have hs : 0 < depth Z (center Z t 0) := by rwa [center_time]
  have hy : pd i (tour Z k P).Y (center Z t) =
      swing Z k P t *ᵥ pd i (delta Z) (center Z t) := by
    change pd i (fun x => swing Z k P (x 0) *ᵥ delta Z x) _ = _
    rw [pd_matrix_mulVec ((cd_time' (swing_cd hZ hP hs)).differentiableAt (by decide))
      ((delta_cd hZ hs).differentiableAt (by decide)),
      delta_center, mulVec_zero, zero_add, center_time]
  rw [Gauge.slip, pd_smul (cd_z.differentiable (by decide) _)
      ((tour_good hZ hP).cd.differentiable (by decide) _),
    Y_center, smul_zero, zero_add, hy, swing, smul_mulVec, smul_smul,
    ← depth, mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one, mulVec_smul,
    mulVec_mulVec, ← Matrix.mul_assoc, mat_mul_inv (sliced_bg _).det_ne, Matrix.one_mul]

private lemma lower_matrix {t} (ht : 0 < depth Z t) :
    bg (center Z t) * (tour Z k P).matrix (center Z t) =
      gate Z k t • aim (P (center Z t)) (vel Z t) := by
  refine ext_col fun i => ?_
  have hj : jacmat (tour Z k P).slip (center Z t) *ᵥ Pi.single i 1 =
      pd i (tour Z k P).slip (center Z t) := (mulVec_single_one ..).trans rfl
  have hr : (tour Z k P).rate t =
      -gate Z k t * ((vel Z t ⬝ᵥ (P (center Z t) *ᵥ vel Z t)) / 2) := rfl
  rw [← mulVec_single_one, ← mulVec_single_one, ← mulVec_mulVec, Gauge.matrix,
    add_mulVec, mulVec_add, hj, center_time, hr, smul_mulVec, outer,
    dotProduct_single, mul_one, mulVec_smul, mulVec_smul, bg_tau, smul_mulVec,
    pd_slip hZ hP ht, pd_delta hZ ht, mulVec_sub, mulVec_smul, aim_vel _ _ (vel_time hZ ht)]
  module

lemma strain_hit (t) :
    (tour Z k P).strain (center Z t) = gate Z k t • P (center Z t) := by
  by_cases ht : 0 < depth Z t
  · rw [Gauge.strain, lower_matrix hZ hP ht]
    simp only [Gauge.loss, Gauge.slip, Pi.smul_apply', Y_center, smul_zero, map_zero,
      zero_add, mul_zero, zero_smul, sub_zero, transpose_smul, ← smul_add,
      aim_symm _ _ (hP.symm _ (center_tube _ _))]
  · have h : k * depth Z (center Z t 0) < 2 := by rw [center_time]; exact out ht
    rw [(strain_off hZ h).self_of_nhds, gate_zero _ _ (out ht), zero_smul]
    rfl

end

namespace Gauge

/-! ## Properties of the affine-periodic vector field -/

variable (g : Gauge)

def clock (t : ℝ) := ∫ u in (0:ℝ)..t, g.rate u

def jump := g.clock (2 * π)

def X (x : V 4) := g.slip x + g.clock (x 0) • tau

private lemma z_shift (t) (x) : defZ (x + tx t 0) = defZ x := by
  simp [defZ, sp_add]

lemma drift (x) : fderiv ℝ defZ x (g.X x) = defZ x * g.loss x := by
  have h : pd 0 defZ x = 0 := by
    rw [← tx_sp x]
    apply (hasDerivAt_tx_left (cd_z.differentiable (by decide) _)).unique
    simp only [defZ, sp_tx]
    exact hasDerivAt_const ..
  rw [X, slip, Pi.smul_apply', map_add, map_smul, map_smul,
    show fderiv ℝ defZ x tau = 0 from h, smul_zero, add_zero]
  rfl

lemma drift_bg (x) : fderiv ℝ bg x (g.X x) = fderiv ℝ bg x (g.slip x) := by
  have h : pd 0 bg x = 0 := by
    rw [← tx_sp x]
    apply (hasDerivAt_tx_left ((contDiff_bg ∞).differentiable (by decide) _)).unique
    simp only [bg, sp_tx]
    exact hasDerivAt_const ..
  rw [X, map_add, map_smul, show fderiv ℝ bg x tau = 0 from h, smul_zero, add_zero]

namespace Good

variable {g} (hg : g.Good)
include hg

lemma clock_deriv (t) : HasDerivAt g.clock (g.rate t) t :=
  let h := hg.cd_rate.continuous
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma cd_clock : ContDiff ℝ ∞ g.clock := by
  rw [contDiff_infty_iff_deriv, show deriv g.clock = g.rate from
    funext fun t => (hg.clock_deriv t).deriv]
  exact ⟨fun t => (hg.clock_deriv t).differentiableAt, hg.cd_rate⟩

lemma cd_slip : ContDiff ℝ ∞ g.slip := cd_z.smul hg.cd

lemma cd_X : ContDiff ℝ ∞ g.X :=
  hg.cd_slip.add ((hg.cd_clock.comp (contDiff_apply ℝ ℝ 0)).smul contDiff_const)

lemma cd_loss : ContDiff ℝ ∞ g.loss :=
  (cd_z.fderiv_right (by simp)).clm_apply hg.cd

lemma pd_X (x : V 4) (i j) : pd i g.X x j = g.matrix x j i := by
  have h : DifferentiableAt ℝ (fun y => g.clock (y 0)) x :=
    (hg.cd_clock.comp (contDiff_apply ℝ ℝ 0)).differentiable (by decide) x
  unfold X
  rw [pd_fun_add (hg.cd_slip.differentiable (by decide) _) (h.fun_smul (differentiableAt_const _)),
    pd_fun_smul h (differentiableAt_const _), pd_const, smul_zero, add_zero,
    pd_time' (hg.clock_deriv _), Pi.add_apply, Pi.smul_apply,
    matrix, Matrix.add_apply, jacmat_apply, Matrix.smul_apply, vecMulVec_apply]
  simp only [smul_eq_mul]
  ring

lemma shift_loss (x) : g.loss (x + tx (2*π) 0) = g.loss x := by
  rw [loss, loss, hg.per, ← fderiv_comp_add_right, funext (z_shift _)]

lemma shift_X (x) : g.X (x + tx (2*π) 0) = g.X x + g.jump • tau := by
  have hf (t) : g.clock (t + 2*π) = g.jump + g.clock t := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := t) g.rate (2*π)
    rw [funext hg.per_rate, zero_add] at h
    have hc := hg.cd_rate.continuous
    rw [jump, clock, clock, clock, h, intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  simp only [X, slip, Pi.smul_apply', z_shift, hg.per _, Pi.add_apply, tx_zero, hf, add_smul]
  abel

lemma shift_pd_X (x) (i) : pd i g.X (x + tx (2*π) 0) = pd i g.X x := by
  rw [pd, ← fderiv_comp_add_right, funext hg.shift_X, fderiv_add_const]
  rfl

end Good
end Gauge

/-! ## Jet bounds for the gauge

We will let the inverse cutoff thickness `k` grow like a small
power of the frequency. All jet bounds are stated pointwise on
ultrapowers (we use `≲` with standard constant). -/

def window : Set ℝ := Icc 0 (2*π)
def box : Set (V 4) := {x | x ∈ tube ∧ x 0 ∈ window}

lemma compact_box : IsCompact box := by
  have e : box = (fun p : ℝ × V 3 => tx p.1 p.2) '' (window ×ˢ disk) := by
    ext x
    refine ⟨fun hx => ⟨(x 0, sp x), ⟨hx.2, hx.1⟩, tx_sp x⟩, ?_⟩
    rintro ⟨⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
    change sp (tx t y) ∈ disk ∧ t ∈ window
    rw [sp_tx]; exact ⟨hy,ht⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_disk).image (continuous_fst.tx continuous_snd)

lemma center_box (Z : Tw) {t} (ht : t ∈ window) : center Z t ∈ box :=
  ⟨center_tube _ _, (center_time Z t).symm ▸ ht⟩

open Ultra

local notation "JB" => JetAt Budget.base

lemma box_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
    {x : Hy (V 4)} (hx : Ev (x ∈ box)) (hf : ContDiff ℝ ∞ f) :
    AllJetAt Budget.base 1 f x :=
  .of_compact compact_box (fun _ _ => hf.contDiffAt) hx

private lemma jet_comp_go {x : Hy ℝ} {f g : Hy (ℝ → ℝ)} {k : Hy ℝ}
    (hk : 1 ≲ k) (hf : JB 3 k f x) (hg : JB 3 1 g (f x)) :
    JB 3 (k^3) (fun y => g (f y)) x := by
  apply JetAt.of_bound (((Budget.Bound.const (Nat.factorial 3)).mul_left hg.bound).mul_left
    (((Budget.bound_base.mpr hk).max hf.bound).pow 3))
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hg.comp x hf, jnorm_comp hg hf⟩

private lemma transition {x : Hy ℝ} (hx : Ev (-2 ≤ x)) :
    JB 3 1 Real.smoothTransition x := by
  rcases ev_or.mp (Ev.of_forall (le_or_gt x 1)) with h|h
  · exact JetAt.of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
      (hx.and h)
  · refine (JetAt.const (c := 1) (.const _)).congr (h.mono fun hi => ?_)
    filter_upwards [lt_mem_nhds hi] with y hy using Real.smoothTransition.one_of_one_le hy.le

private lemma jet_inv {x k : Hy ℝ} {f : Hy (ℝ → ℝ)} (hk : 1 ≲ k) (hf : JB 3 1 f x)
    (h : Ev (f x ≠ 0)) (hi : (f x)⁻¹ ≲ k) : JB 3 (k^4) (fun y => (f y)⁻¹) x := by
  have hb : JB 3 k (fun y => (f x)⁻¹ * f y) x := by
    simpa only [mul_one, smul_eq_mul] using hf.const_smul (Budget.bound_base.mpr hi)
  have ha : JB 3 1 (fun y => y⁻¹) ((f x)⁻¹ * f x) := by
    apply JetAt.of_compact (s := {(1:ℝ)}) isCompact_singleton
    · rintro _ rfl; exact contDiffAt_id.inv one_ne_zero
    · exact h.mono fun h => inv_mul_cancel₀ h
  have hc := (jet_comp_go hk hb ha).const_smul (Budget.bound_base.mpr hi)
  simp only [show ∀ a : ℝ, a ^ 4 = a * a ^ 3 from fun a => pow_succ' a 3]
  apply hc.congr
  exact h.mono fun hi => .of_forall fun y => by
    dsimp only
    rw [mul_inv, inv_inv, smul_eq_mul, inv_mul_cancel_left₀ hi]

variable [RaysAPI] {Z : Tw} {t : Hy ℝ} (hZ : Valid Z)
include hZ

lemma vel_bound (ht : Ev (t ∈ window)) : ‖vel Z t‖ ≲ 1 := by
  obtain ⟨M,h⟩ := cycle_bound hZ 0
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (ht.mono fun ht => (h t ht).1)).trans (.const M)

private lemma ray_jets (ht : Ev (t ∈ window)) (hd : Ev (0 < depth Z t)) :
    JB 3 1 (center Z) t ∧ JB 3 1 (vel Z) t := by
  obtain ⟨M,h⟩ := cycle_bound hZ 3
  constructor
  · exact JetAt.of_bound (.const M) ((ht.and hd).mono fun ⟨ht,hd⟩ =>
      ⟨(center_cd hZ hd).of_le (by decide), ((h t ht).2 hd).1⟩)
  · exact JetAt.of_bound (.const M) ((ht.and hd).mono fun ⟨ht,hd⟩ =>
      ⟨(vel_cd hZ hd).of_le (by decide), ((h t ht).2 hd).2⟩)

section
omit [RaysAPI] hZ

private lemma switched {k : Hy ℝ} (hk : 1 ≲ k) (h : Ev (2 ≤ k * depth Z t))
    (hd : JB 3 1 (depth Z) t) :
    JB 3 (k ^ 3) (gate Z k) t ∧ JB 3 (k ^ 4) (fun y => (depth Z y)⁻¹) t := by
  constructor
  · have ha : JB 3 k (fun y => k * depth Z y - 2) t := by ajprice [hk, hd]
    have hb := transition (x := k * depth Z t - 2) (h.mono fun hi => by linarith only [hi])
    exact (jet_comp_go hk ha hb : JB 3 _ (fun y => Real.smoothTransition (k * depth Z y - 2)) t)
  · apply jet_inv hk hd
    · exact h.mono fun hi e => by rw [e, mul_zero] at hi; norm_num at hi
    · aprice [h]

private lemma aim_jet {p : Hy (ℝ → Mat 4 4)} {l : Hy (ℝ → V 4)} {A : Hy ℝ}
    (hp : JB 3 A p t) (hl : JB 3 1 l t) :
    JB 3 A (fun y => aim (p y) (l y)) t := by
  unfold aim
  ajprice [hp, hl]

end
variable {A k : Hy ℝ} {P : Hy Rep}
include hZ

private lemma tour_on (hk : 1 ≲ k) (ht : Ev (t ∈ window)) (h : Ev (2 ≤ k * depth Z t))
    (hp : JB 3 A P (center Z t)) :
    JB 3 1 (center Z) t ∧ JB 3 (k^7 * A) (swing Z k P) t ∧
    JB 3 (k^7 * A) ((tour Z k P).rate) t := by
  have hd : Ev (0 < depth Z t) := h.mono fun hi => by
    rw [depth_eq] at hi ⊢
    refine (abs_nonneg _).lt_of_ne' fun e => ?_
    rw [e, mul_zero] at hi
    norm_num at hi
  obtain ⟨hc,hv⟩ := ray_jets hZ ht hd
  have hb : Ev (center Z t ∈ box) := ht.mono (center_box Z)
  have hpc : JB 3 A (fun y => P (center Z y)) t := hc.comp_left hp (.const _)
  obtain ⟨hg,hd'⟩ := switched hk h (hc.comp_left (box_jet hb cd_z 3) (.const _))
  refine ⟨hc, ?_, ?_⟩
  · have ha : JB 3 A (fun y => aim (P (center Z y)) (vel Z y)) t := aim_jet hpc hv
    have hi : JB 3 1 (fun y => (bg (center Z y))⁻¹) t := hc.comp_left (box_jet hb cd_inverse 3) (.const _)
    unfold swing
    have hz := (hg.mul hd' (.const _)).smul (JPrice.mm hi ha (JPrice.one_times _)) (.const _)
    exact hz.mono (by aprice [])
  · simp only [tour, sound]
    ajprice [hk, hg, hpc, hv]

private lemma tour_price (hk : 1 ≲ k) {x : Hy (V 4)} (hx : Ev (x ∈ box))
    (hp : JB 3 A P (center Z (x 0))) :
    JB 3 (k^7 * A) ((tour Z k P).Y) x ∧
    JB 3 (k^7 * A) ((tour Z k P).rate) (x 0) := by
  rcases ev_or.mp (Ev.of_forall (lt_or_ge (k * depth Z (x 0)) 2)) with h|h
  · exact ⟨JetAt.zero.congr (h.mono (tour_off hZ)), JetAt.zero.congr (h.mono (rate_off hZ))⟩
  obtain ⟨hc,hs,hr⟩ := tour_on hZ hk hx.right h hp
  refine ⟨?_,hr⟩
  have hi := box_jet hx contDiff_id 3
  have ht := hi.apply 0
  change JB 3 (k^7*A) (fun y : V 4 => swing Z k P (y 0) *ᵥ (id y - center Z (y 0))) x
  have hc' := hi.sub (ht.comp_left hc (.const _))
  exact (JPrice.mVec (ht.comp_left hs (.const _)) hc' (JPrice.times_one _))

omit [RaysAPI] hZ in
private lemma strain_jet {g : Hy Gauge} {x : Hy (V 4)} (hx : Ev (x ∈ box))
    (hy : JB 3 A g.Y x) (hr : JB 3 A g.rate (x 0)) : JB 2 A g.strain x := by
  have hs : JB 3 A g.slip x := JPrice.smul (box_jet hx cd_z 3) hy (JPrice.one_times _)
  have hk : Ev ((2 : ℕ) ≤ 3) := .of_forall (by intro; decide)
  have hj : JB 2 A (jacmat g.slip) x := JPrice.mat fun i j => (JetAt.pd j hs).apply i
  have ht := ((box_jet hx contDiff_id 3).apply 0).comp_left hr (.const _)
  have hm : JB 2 A g.matrix x :=
    hj.add (JPrice.smul (ht.of_le hk) (JetAt.const (.const _)) (JPrice.times_one _))
  have hb := box_jet hx (contDiff_bg ∞)
  have hm' : JB 2 A (fun x => bg x * g.matrix x) x := JPrice.mm (hb _) hm (JPrice.one_times _)
  unfold Gauge.strain Gauge.loss
  ajprice [hm', hy, hs, hb, hb.fderiv, (box_jet hx cd_z).fderiv]

lemma tour_jet (hk : 1 ≲ k) {x : Hy (V 4)} (hx : Ev (x ∈ box)) (hp : JB 3 A P (center Z (x 0))) :
    JB 2 (k^7 * A) (tour Z k P).strain x :=
  strain_jet hx (tour_price hZ hk hx hp).1 (tour_price hZ hk hx hp).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe
