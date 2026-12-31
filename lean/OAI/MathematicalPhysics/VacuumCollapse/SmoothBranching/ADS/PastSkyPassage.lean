module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISpine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Port
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Route
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSkyThroat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Bright
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTransit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchFloating
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps

/-!
# Passage through the alley

Compare ADb. Here we obtain the `PassageAPI` used in Dawn. At any
successful end shot, the reversed history gives a piece, extending
to the terminal slab and suitable there for the common camera. It has
the launch as its bottom port. We put the lab information, evolution
estimates, wall condition and launch identification together.

The argument is in three parts: Bearing, Glass and Portage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Preparation for building the alley

* `timeline`: reversal cylinder, from a little before launch through the
  terminal slab. Stereographic coordinates, reversal time.
* `hingeWall f`: fields of the reflecting spacetime read from the history.
* `BearingAPI`: common camera and marker.
* `SilverAPI`: for a through history with good score, closeness estimates.
* `GlassAPI`: using these, we have a solution with wall.

We use these en route to `PassageAPI`.
-/

@[expose] public section

namespace Sky

open Ultra Years Camera Action WGeo Wave
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

lemma stereo_time (x : V 4) : (ESU.stereo.symm x).1 = x 0 := by rfl

variable [Request] [Design]

section

variable [Moment] [Tempo]

def timeline : Set (V 4) :=
  {p ∈ tube | p 0 ∈ Set.Ioo (Strip.time (-1)) (fullT + 120)}

/-- Duration and margins. -/
structure Hours : Prop where
  long : 1000 ≤ fullT
  reach : fullT + 130 ≤ Yard.reach
  span : fullT + 130 ≤ Yard.span
  wait : 100 ≤ L
  late : ∀ t ∈ band, 100 ≤ t
  width : M ^ (0.3 : ℝ) ≤ r2 / 100

omit [Tempo] in
lemma r0_small : r0 < 1 := r0_lt_h.trans (h_lt_d.trans d_lt_one)

omit [Tempo] in
lemma r2_before : r2 < r0 := r2_lt_r1.trans r1_lt_r0

omit [Tempo] in
lemma strip_begins : 0 < Strip.time (-1) := by
  rw [Strip.time, neg_one_mul, ← sub_eq_add_neg]
  exact sub_pos.mpr r2_before

omit [Tempo] in
lemma strip_ends : Strip.time 6 < 7 := by
  unfold Strip.time
  linarith only [r2_before, r0_small]

lemma reel_sub : reel ⊆ timeline :=
  fun _ hp => ⟨hp.1, lt_of_lt_of_le (by unfold Strip.time; linarith only [r2_pos]) hp.2.1,
    hp.2.2.trans_lt (by gcongr; norm_num)⟩

lemma Hours.slab_sub (h : Hours) : slab ⊆ reel :=
  fun _ hp => ⟨hp.1, le_trans (by linarith only [r0_small, r2_pos]) (h.late _ hp.2), hp.2.2⟩

lemma timeline_times {p : V 4} (hp : p ∈ timeline) : |p 0| < fullT + 120 :=
  (abs_of_pos (strip_begins.trans hp.2.1)).trans_lt hp.2.2

lemma Hours.within {p : V 4} (h : Hours) (hp : p ∈ timeline) : p 0 < fullT + 2 * L :=
  hp.2.2.trans (by linarith only [h.wait])

end

section

variable [Scene] [Pace] [Puffer] [Yard]

def setting [UIdx] : Setup where
  g := Yard.g
  α := 1 + Puffer.d0
  R := rot Puffer.ω
  shift := Yard.psiInv - id

/-- Camera and wall parameter information. -/
structure Bearing [UIdx] : Prop where
  hours : Hours
  gauge : Yard.Gauge
  prepared : Prepared setting
  lab : Lab
  clock (q : cyl) : q.1 ∈ Set.Icc r0 (setting.α * fullT + 4) → unwind q ∈ timeline
  oriented (q : cyl) : unwind q ∈ timeline →
    0 < (jac cyl (flat 4) unwind q *ᵥ Pi.single 0 1) 0
  mark (s : ℝ) (θ : sph 2) :
    let y := tx s ((setting.R s)ᵀ *ᵥ θ.1)
    Yard.mark (y + setting.shift y) = (setting.α * s, θ)

class BearingAPI : Prop where
  bearing : Ev Bearing

end

abbrev film (f : ESU → Phase) : Rep := unframe ESU.stereo.symm f

section

variable [Scene] [Pace] [Yard]

def hingeWall [Puffer] [UIdx] (f : ESU → Phase) : Wall (flat 4) where
  h := Lor.ofSlice (film f)
  Ω := defZ
  mark := Yard.mark

variable [Stage]

/-- Background matching; sliced throughout, crudely close, jet-close at the end. -/
structure Clear [UIdx] (f : ESU → Phase) : Prop where
  matching (p : V 4) : p ∈ timeline → film pump p = Yard.g p
  sliced (p : V 4) : p ∈ timeline → Sliced (film f p)
  vertical (p : V 4) : p ∈ timeline → bil (film f p) (tx 1 0) (tx 1 0) < 0
  crude (p : V 4) : p ∈ timeline → ‖film f p - bg p‖ ≤ d
  close (p : V 4) : p ∈ slab → jnorm cost (film f - Yard.g) p ≤ err

abbrev Done [UIdx] (f : ESU → Phase) := Book (Strip.time (-1)) (fullT + 2 * L) f

class SilverAPI : Prop where
  clear : Ev (Hours → ∀ [Horizon], tT = fullT → ∀ f : ESU → Phase,
    Escape.Paid (paper f) → Clear f)

class GlassAPI [Puffer] : Prop where
  good [UIdx] {f : ESU → Phase} :
    Bearing → Done f → Clear f → (hingeWall f).Good ∞ timeline

end

end Sky
end

/-!
# The bearing

* Undoing the marking: the gauge change followed by a screw motion
  (compare the shared camera setup). On the wall in active range
  this gives the right compact first form, exactly.
* This setting is suitable for the cut. Also, timing inequalities
  on the common timeline, and orientation for the marking.

Providers: `LabAPI`, `BearingAPI`.
-/

section
namespace Sky

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

sb_fix_matrix

/-! ## Rotation conventions -/

section

lemma rod (q : S3) (v : V 3) :
    S3.rotate q *ᵥ v = v + (2 * reQ q.1) • cross3 (imQ q.1) v +
      (2 : ℝ) • cross3 (imQ q.1) (cross3 (imQ q.1) v) := by
  have comm : mulQ q.1 (packQ v 0) = mulQ (packQ v 0) q.1 +
      packQ ((2 : ℝ) • cross3 (imQ q.1) v) 0 := by
    apply Qext
    · rw [imQ_add, mulQ_im, mulQ_im, imQ_packQ, reQ_packQ, imQ_packQ, cross3_swap v]
      module
    · rw [reQ_add, reQ_packQ, add_zero, mulQ_re_swap]
  rw [S3.rotate_mulVec, S3.adj, comm, add_mulQ, mulQ_assoc, S3.mulQ_inv_right,
    mulQ_one, imQ_add, imQ_packQ, mulQ_im, show q⁻¹.1 = conjQ q.1 from rfl]
  simp only [conjQ, reQ_packQ, imQ_packQ, smul_cross3, cross3_neg,
    cross3_swap (cross3 _ _) (imQ _)]
  module

variable [Collar.ShiftAPI]

lemma rot_eq_rotation (w : V 3) : rot w = Collar.rotation w := by
  funext t
  obtain rfl | hw := eq_or_ne w 0
  · rw [rot, smul_zero, S3.exp_zero, S3.rotate_one, Collar.rotation_zero_axis]
  let u := Collar.unit w
  let s := t / 2 * rad w
  have hr : Collar.radius w = rad w := by
    change Real.sqrt |w ⬝ᵥ w| = _
    rw [rad, abs_of_nonneg (show 0 ≤ w ⬝ᵥ w by simpa using dotProduct_star_self_nonneg w)]
  have hw' : (sph.toSph w).1 = u := by
    rw [sph.toSph, dite_eq_left hw]
    change dir w = Collar.unit w
    rw [dir, Collar.unit, hr]
  have hc (x : V 3) : Hyp.crossMat u *ᵥ x = cross3 u x := Collar.cross_mulVec u x
  have hs : Collar.radius w * t = 2 * s := by rw [hr]; dsimp [s]; ring
  have hd : 1 - Real.cos (2 * s) = 2 * (Real.sin s) ^ 2 := by
    rw [Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq s]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [rot, rod, S3.exp_smul, Collar.rotation]
  simp only [S3.polar, reQ_packQ, imQ_packQ, hw', hs, Cal.cos_real,
    Cal.sin_real, hd, Real.sin_two_mul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  rw [smul_cross3, smul_cross3, cross3_smul, hc, hc]
  module

lemma rot_cd (w : V 3) (t : ℝ) : ContDiffAt ℝ ∞ (rot w) t := by
  rw [rot_eq_rotation]
  exact (Cal.niceAtM_real.mp (Collar.nice_rotation w t)).contDiffAt

lemma deriv_rot (w : V 3) : deriv (rot w) = fun t => Hyp.crossMat w * rot w t := by
  rw [rot_eq_rotation]
  funext t
  rw [← Cal.dotM_real (Collar.nice_rotation w t), Collar.dot_rotation]

lemma norm_crossMat_mul (w : V 3) (A : Mat 3 3) :
    ‖Hyp.crossMat w * A‖ ≤ 2 * ‖w‖ * ‖A‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  change ‖(Hyp.crossMat w *ᵥ A.col j) i‖ ≤ _
  rw [Collar.cross_mulVec, Collar.spin, mul_assoc, two_mul]
  have h (a b : Fin 3) : ‖w a * A.col j b‖ ≤ ‖w‖ * ‖A‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm w a) (Matrix.norm_entry_le_entrywise_sup_norm A)
      (norm_nonneg _) (norm_nonneg _)
  split_ifs <;> exact (norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _))

omit [Collar.ShiftAPI] in
lemma norm_rot (w : V 3) (t : ℝ) : ‖rot w t‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  apply (norm_le_pi_norm ((rot w t).col j) i).trans
  apply (norm_le_rad _).trans
  rw [← Matrix.mulVec_single_one, rot, S3.rotate_rad]
  simp [rad]

lemma norm_rot_step (w : V 3) (t : ℝ) (i : ℕ) :
    ‖iteratedDeriv (i + 1) (rot w) t‖ ≤ 2 * ‖w‖ * ‖iteratedDeriv i (rot w) t‖ := by
  let f := (LinearMap.mulLeft ℝ (Hyp.crossMat w)).toContinuousLinearMap
  rw [iteratedDeriv_succ', show deriv (rot w) = f ∘ rot w from deriv_rot _,
    iteratedDeriv, f.iteratedFDeriv_comp_left (rot_cd w t)
      (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))]
  exact norm_crossMat_mul w (iteratedDeriv i (rot w) t)

lemma slow_spin {w : V 3} (hw : 2 * ‖w‖ ≤ 1) (t : ℝ) (k : ℕ) :
    jnorm k (fun s => rot w s - rot w t) t ≤ 2 * ‖w‖ := by
  have h (i : ℕ) : ‖iteratedDeriv i (rot w) t‖ ≤ 1 := by
    induction i with
    | zero => rw [iteratedDeriv_zero]; exact norm_rot ..
    | succ i ih =>
      exact (norm_rot_step ..).trans ((mul_le_of_le_one_right (by positivity) ih).trans hw)
  refine jnorm_le_iff.mpr fun i _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  cases i with
  | zero =>
    rw [iteratedDeriv_zero, sub_self, norm_zero]
    positivity
  | succ i =>
    rw [iteratedDeriv_succ', deriv_sub_const_fun, ← iteratedDeriv_succ']
    exact (norm_rot_step ..).trans (mul_le_of_le_one_right (by positivity) (h _))

end

/-! ## The laboratory -/

open WGeo Wave Canvas Ultra

local notation "X" => flat 4

lemma cd_flip {k : ℕ∞ω} : Cd X X k timeFlip :=
  (cd_iff_contDiff X X).mpr ((matCL 4 4) (eta 4)).contDiff

lemma jac_flip (x : V 4) : jac X X timeFlip x = eta 4 := by
  rw [jac_flat, show timeFlip = (matCL 4 4) (eta 4) from rfl,
    ((matCL 4 4) (eta 4)).fderiv]
  exact (matCL 4 4).symm_apply_apply _

lemma z_flip (x : V 4) : defZ (timeFlip x) = defZ x := by
  rw [defZ, defZ, sp_timeFlip]

lemma flip_bg : (flat 4).pullback X timeFlip bg = bg := by
  funext x
  rw [Mfd.pullback, jac_flip]
  apply bil_ext; intro v w
  rw [bil_pull]
  change bil _ (timeFlip v) (timeFlip w) = _
  simp only [bil_bg, timeFlip_coord, sp_timeFlip, neg_mul_neg]

lemma smooth_screw [Collar.ShiftAPI] (a : ℝ) (w : V 3) (x : V 4) :
    ContDiffAt ℝ ∞ (Collar.screw a w) x :=
  (Cal.niceV_real.mp (Collar.nice_screw a w x)).contDiffAt

lemma cd_screw [Collar.ShiftAPI] (a : ℝ) (w : V 3) :
    Cd X X ∞ (Collar.screw a w) :=
  (cd_iff_contDiff X X).mpr (contDiff_iff_contDiffAt.mpr (smooth_screw a w))

lemma screw_bg [Collar.ShiftAPI] (a : ℝ) (w : V 3) :
    (flat 4).pullback X (Collar.screw a w) bg = Collar.shift a w := by
  funext x
  have e : Cal.Jac (Collar.screw a w) x = jac X X (Collar.screw a w) x := by
    rw [← jacmat_eq_jac]
    ext i j
    rw [Cal.Jac, Matrix.of_apply, Cal.D_real]
    exact pd_apply ((smooth_screw a w x).differentiableAt (by simp)) i
  rw [Mfd.pullback, ← e]
  exact Collar.pull_screw a w x

variable [Request] [Design] [Scene]

section

variable [Puffer] [Yard] [UIdx]

/-- Go to inertial coordinates via the lab. -/
def inert : V 4 → V 4 :=
  timeFlip ∘ Collar.screw Puffer.d0 Puffer.ω ∘ timeFlip ∘ Yard.psi

def toYard : V 4 → V 4 :=
  Yard.psiInv ∘ timeFlip ∘ Collar.unscrew Puffer.d0 Puffer.ω ∘ timeFlip

variable [Collar.ShiftAPI]

lemma toYard_inert (hg : Yard.Gauge) (ha : 1 + Puffer.d0 ≠ 0) (x : V 4) :
    toYard (inert x) = x := by
  simp only [toYard, inert, Function.comp_apply, timeFlip_timeFlip, Collar.unscrew_screw ha]
  exact hg.left_inv x

lemma z_inert (hg : Yard.Gauge) (x : V 4) :
    defZ x = Yard.scale x * defZ (inert x) := by
  rw [hg.ratio x, inert, Function.comp_apply, z_flip, Function.comp_apply, Function.comp_apply,
    show defZ = Collar.z from rfl, Collar.z_screw]
  rw [← show defZ = Collar.z from rfl, z_flip]

lemma inert_formula (x : V 4) : inert x = tx ((1 + Puffer.d0) * Yard.psi x 0)
    (rot Puffer.ω (Yard.psi x 0) *ᵥ sp (Yard.psi x)) := by
  rw [rot_eq_rotation, inert]
  change timeFlip (tx _ (Collar.rotation _ (-(timeFlip _ 0)) *ᵥ sp (timeFlip _))) = _
  rw [timeFlip_tx, Function.comp_apply, timeFlip_coord, neg_neg, mul_neg, neg_neg, sp_timeFlip]

omit [Collar.ShiftAPI] [Puffer] in
lemma lab_face (hg : Yard.Gauge) {x : V 4} (hx : defZ x = 0) : defZ (Yard.psi x) = 0 :=
  (mul_eq_zero.mp ((hg.ratio x).symm.trans hx)).resolve_left (hg.scale_pos x).ne'

lemma inert_mark (hg : Yard.Gauge) {x : V 4} (hx : defZ x = 0) :
    inert x = cylMap (Yard.mark x) := by
  have h := sph.rad_smul_incl_toSph (sp (Yard.psi x))
  rw [defZ_zero.mp (lab_face hg hx), one_smul] at h
  rw [inert_formula, ← h]
  rfl

lemma inert_unwind (hg : Yard.Gauge) (ha : 1 + Puffer.d0 ≠ 0) (q : cyl) :
    inert (unwind q) = cylMap q := by
  simp only [inert_formula, unwind, hg.right_inv _, tx_zero, sp_tx]
  rw [Matrix.mulVec_mulVec, rot, S3.rotate_mul_transpose, Matrix.one_mulVec,
    mul_div_cancel₀ _ ha]
  rfl

lemma lab_of_shift (hg : Yard.Gauge) (ha : 1 + Puffer.d0 ≠ 0)
    (hact : ∀ x : V 4, |x 0| ≤ Yard.reach → defZ x = 0 →
      Yard.g x = Yard.act (rev (Collar.shift Puffer.d0 Puffer.ω)) x) : Lab := by
  have et : unwind = toYard ∘ cylMap := by
    funext q
    rw [Function.comp_apply, ← inert_unwind hg ha, toYard_inert hg ha]
  have ez (q : cyl) : defZ (unwind q) = 0 := by
    rw [z_inert hg, inert_unwind hg ha, defZ_cylMap, mul_zero]
  refine ⟨?_, ez, ?_, ?_, ?_⟩
  · rw [et]
    have hi := (cd_iff_contDiff X X).mpr hg.smooth_inv
    have hs : Cd X X ∞ (Collar.unscrew Puffer.d0 Puffer.ω) := cd_screw _ _
    exact (hi.comp (cd_flip.comp (hs.comp cd_flip))).comp cd_cylMap
  · intro q
    exact injective_cylMap ((inert_mark hg (ez q)).symm.trans (inert_unwind hg ha q))
  · intro x hx
    rw [et, Function.comp_apply, ← inert_mark hg hx, toYard_inert hg ha]
  · intro φ q he hφ htime
    have eh : inert ∘ φ =ᶠ[𝓝 q] cylMap :=
      he.mono fun _ h => (inert_mark hg h.1).trans (congrArg cylMap h.2)
    have hp : Cd X X 1 Yard.psi := (cd_iff_contDiff X X).mpr (hg.smooth.of_le (by simp))
    have hp' := cd_flip.comp hp
    have hs := (cd_screw Puffer.d0 Puffer.ω).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hc := hs.comp hp'
    have hd : Cd X X 1 inert := cd_flip.comp hc
    have ep : Yard.g (φ q) =
        Yard.scale (φ q) ^ 2 • (flat 4).pullback X inert bg (φ q) := by
      rw [inert, Mfd.pullback_comp cd_flip.cdAt hc.cdAt, flip_bg,
        Mfd.pullback_comp hs.cdAt hp'.cdAt, screw_bg, Mfd.pullback_comp cd_flip.cdAt hp.cdAt,
        hact _ htime he.self_of_nhds.1, Mfd.pullback, Mfd.pullback, jac_flip, Yard.act,
        jacmat_eq_jac]
      rfl
    rw [cylMetric, ← (Mfd.pullback_congr (N := X) eh bg).self_of_nhds,
      Mfd.pullback_comp hd.cdAt hφ, Mfd.pullback, ep, smul_pull]
    rfl

end

open Camera Years
open scoped Real

lemma small_tol [Sparse] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {T : Hy ℝ} (h : Yard.Small f T) :
    Ev (∀ x, jnorm cost f x ≤ tol) := by
  obtain ⟨b, hb⟩ := h.bound cost
  have he : Ev (√M * d ^ (-b) ≤ tol) := by
    unfold tol; price []
  filter_upwards [hb, he] using fun i h₁ h₂ x => (h₁ x).trans h₂

lemma time_error {f : V 4 → V 4} [UIdx] (h : ∀ x, jnorm cost (f - id) x ≤ tol) (x) :
    |f x 0 - x 0| ≤ tol :=
  (norm_le_pi_norm (f x - x) 0).trans ((norm_le_jnorm cost (f - id) x).trans (h x))

section

variable [Sparse] [Puffer] [PufferOK]

lemma tolerances :
    Ev (|Puffer.d0| ≤ tol ∧ 2 * ‖Puffer.ω‖ ≤ tol ∧ tol ≤ 0.01 ∧
      100 * tol ≤ r2 ∧ tol + Yard.reach ≤ 20 / m) := by
  have he : Ev (2 * (M * d ^ (-(c 158 : ℝ))) ≤ tol) := by unfold tol; price []
  have hf : Ev (tol ≤ 0.01 ∧ 100 * tol ≤ r2 ∧ tol ≤ 15 / m) := by
    unfold tol r2; price []
  filter_upwards [PufferOK.speed, he, hf] with i h e f
  exact ⟨by linarith only [h, e, norm_nonneg Puffer.ω, abs_nonneg Puffer.d0],
    by linarith only [h, e, abs_nonneg Puffer.d0], f.1, f.2.1,
    calc
      _ ≤ 15 / m + 5 / m := add_le_add_left f.2.2 _
      _ = _ := by rw [← add_div]; norm_num⟩

public theorem makeLab [Yard] [YardOK] [YardGate] [Collar.ShiftAPI] : LabAPI where
  good := by
    filter_upwards [YardOK.gauge, YardGate.tracks.collar, PufferOK.wall,
      small_tol YardOK.small, tolerances] with i hg hc hw hs h
    obtain ⟨hd, -, he, -, hr⟩ := h
    refine lab_of_shift hg (by linarith only [(abs_le.mp hd).1, he]) ?_
    intro x ht hz
    have hz' := (z_flip _).trans (lab_face hg hz)
    have ha : Puffer.active (timeFlip (Yard.psi x)) := by
      constructor
      · rw [timeFlip_coord, abs_neg]
        rw [← sub_add_cancel (Yard.psi x 0) (x 0)]
        exact (abs_add_le _ _).trans
          ((add_le_add (time_error hs x) ht).trans hr)
      · rw [hz']
        exact neg_nonpos.mpr (pow_nonneg d_pos.le _)
    rw [hc x ht hz.ge (by rw [hz]; norm_num), Yard.past, Yard.act, rev, hw _ ha hz']
    rfl

end

/-! ## The setting -/

lemma on_time [Sparse] [Pace] [Timing] : Ev Hours := by
  have he : Ev (1000 ≤ fullT ∧ fullT + 130 ≤ Yard.reach ∧ fullT + 130 ≤ Yard.span ∧
      100 ≤ L ∧ 100 ≤ (1 - gam / 10) * fullT ∧ M ^ (0.3 : ℝ) ≤ r2 / 100) := by
    unfold Yard.reach Yard.span gam L r2
    price [Timing.full]
  filter_upwards [he] with i h
  obtain ⟨a, b, e, f, j, k⟩ := h
  exact ⟨a, b, e, f, fun _ ht => j.trans ht.1, k⟩

omit [Request] [Design] [Scene] in
/-- Read the sign of the cylinder time derivative without needing jet bounds.
We only need crude time displacement and no vanishing (via metric). -/
lemma jac_time_pos {f : cyl → V 4} (hf : Cd cyl X 1 f) {a b : ℝ} (hab : a < b)
    {z : sph 2} (hrise : f (a, z) 0 < f (b, z) 0)
    (hn : ∀ t ∈ Icc a b, (jac cyl X f (t, z) *ᵥ Pi.single 0 1) 0 ≠ 0) :
    0 < (jac cyl X f (a, z) *ᵥ Pi.single 0 1) 0 := by
  have h : ContDiff ℝ 1 (fun t : ℝ => f (t, z)) :=
    (cd_iff_contDiff line X).mp (hf.comp
      (((cd_iff_contDiff line line).mpr contDiff_id).prodMk cd_const))
  let g (t : ℝ) := f (t, z) 0
  have hg : ContDiff ℝ 1 g := contDiff_pi.mp h 0
  have hd (t : ℝ) : (jac cyl X f (t, z) *ᵥ Pi.single 0 1) 0 = deriv g t := by
    have he : vprod 1 2 (1, 0) = Pi.single 0 1 := by funext i; fin_cases i <;> rfl
    rw [← he, ← jac_partial_left hf.cdAt, jac_mulVec]
    exact (hasDerivAt_pi.mp (h.differentiable one_ne_zero t).hasDerivAt 0).deriv.symm
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab hg.continuous.continuousOn
    (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt)
  rw [hd]
  by_contra! hneg
  have hpos : 0 ≤ deriv g c :=
    (hc'.symm ▸ (div_pos (sub_pos.mpr hrise) (sub_pos.mpr hab))).le
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hc.1.le
    (hg.continuous_deriv le_rfl).continuousOn ⟨hneg, hpos⟩
  exact hn t ⟨ht.1, ht.2.trans hc.2.le⟩ ((hd t).trans e)

variable [Puffer] [Yard]

lemma sign_nonzero [UIdx] (hl : Lab) (hg : Yard.Gauge) (hy : Yard.Setup)
    (q : cyl) (hq : |unwind q 0| ≤ Yard.reach) :
    (jac cyl X unwind q *ᵥ Pi.single 0 1) 0 ≠ 0 := by
  have h := hl.metric unwind q (Eventually.of_forall fun y => ⟨hl.face y, hl.right y⟩)
    ((hl.cd q).of_le (by simp)) hq
  let v := jac cyl X unwind q *ᵥ Pi.single 0 1
  have hn : bil (Yard.g (unwind q)) v v < 0 := by
    unfold v
    rw [Mfd.pullback] at h
    rw [← bil_pull, h, smul_bil, bil_single, cylMetric_zero_zero]
    exact mul_neg_of_pos_of_neg (pow_pos (hg.scale_pos _) _) neg_one_lt_zero
  intro e
  rw [(hy.long.sliced _).spacelikeTime v hn.le e, bil_zero_left] at hn
  exact lt_irrefl _ hn

variable [Pace]

lemma bearing_of_setting [UIdx] (hl : Lab) (hg : Yard.Gauge) (hy : Yard.Setup)
    (h : Hours) (hp : Prepared setting)
    (ht : tol ≤ 0.01) (hw : 100 * tol ≤ r2)
    (he : ∀ q : cyl, |unwind q 0 - q.1 / setting.α| ≤ tol) : Bearing := by
  have ha := hp.rate.1
  have ha' : 0 < setting.α := by linarith only [ha]
  refine ⟨h, hg, hp, hl, ?_, ?_, ?_⟩
  · intro q hq
    have hu : q.1 / setting.α ≤ fullT + 5 :=
      (div_le_iff₀ ha').mpr (by linarith only [hq.2, ha])
    have hd : r0 - 2 * tol ≤ q.1 / setting.α := by
      apply (le_div_iff₀ ha').mpr
      have ht' : 0 ≤ tol := (abs_nonneg _).trans (he q)
      linarith only [hq.1, ht',
        mul_le_mul_of_nonneg_left (abs_le.mp hp.input.rate).2 r0_pos.le,
        mul_le_mul_of_nonneg_right r0_small.le ht', mul_le_mul_of_nonneg_left ha ht']
    obtain ⟨e₁, e₂⟩ := abs_le.mp (he q)
    refine ⟨defZ_nonneg.mp (hl.face _).ge, ?_, by linarith only [e₂, ht, hu]⟩
    unfold Action.Strip.time
    linarith only [e₁, hd, hw, r2_pos]
  · rintro ⟨a, z⟩ hq
    have hd (t) : -tol ≤ unwind (t, z) 0 - t / setting.α ∧
        unwind (t, z) 0 - t / setting.α ≤ tol := abs_le.mp (he _)
    have hf : (a + setting.α) / setting.α = a / setting.α + 1 := by
      rw [add_div, div_self ha'.ne']
    apply jac_time_pos (hl.cd.of_le (by simp)) (lt_add_of_pos_right a ha')
    · linarith only [hd a, hd (a + setting.α), hf, ht]
    · intro t ht'
      apply sign_nonzero hl hg hy
      apply le_trans _ h.reach
      rw [abs_le]
      obtain ⟨e₁, e₂⟩ := abs_lt.mp (timeline_times hq)
      constructor
      · linarith only [hd a, hd t, div_le_div_of_nonneg_right ht'.1 ha'.le, ht, e₁]
      · linarith only [hd a, hd t, div_le_div_of_nonneg_right ht'.2 ha'.le, ht, hf, e₂]
  · intro s θ y
    change Yard.mark (y + (Yard.psiInv y - y)) = _
    have ew : unwind (setting.α * s, θ) = Yard.psiInv y := by
      simp only [unwind, show setting.α * s / (1 + Puffer.d0) = s from
        mul_div_cancel_left₀ s ha'.ne']
      rfl
    rw [add_sub_cancel, ← ew, hl.right]

public theorem makeBearing [Sparse] [YardOK] [PufferOK] [Collar.ShiftAPI]
    [Timing] [LabAPI] [Bright] : BearingAPI where
  bearing := by
    filter_upwards [on_time, YardOK.gauge, YardOK.setup, tolerances,
      small_tol YardOK.long.small, small_tol YardOK.small_inv, Bright.bright, Bright.rate,
      LabAPI.good] with i h hg hy hs eg ei bright rate hl
    obtain ⟨hd, hw, ht, hr, -⟩ := hs
    refine bearing_of_setting hl hg hy h ⟨?_, ?_, h.long, r0_small.le⟩ ht hr ?_
    · refine
        { slow := rate
          smooth := fun _ _ => hy.long.smooth.contDiffAt.of_le
            (WithTop.coe_le_coe.mpr (le_top : (cost : ℕ∞) ≤ ⊤))
          close := fun p _ => eg p
          bright := bright
          rate := ?_
          rot := fun _ => S3.rotate_transpose_mul _
          rot_smooth := fun t => rot_cd _ t
          rot_slow := fun t =>
            (slow_spin (hw.trans (ht.trans (by norm_num))) t cost).trans hw
          shift_small := fun _ => ei _
          shift_smooth := fun _ => (hg.smooth_inv.sub contDiff_id).contDiffAt
          shift_sphere := ?_ }
      · change |1 + Puffer.d0 - 1| ≤ tol
        rwa [add_sub_cancel_left]
      · intro q p
        rw [← rad_eq_one, ← defZ_zero, hg.ratio]
        have e : p = Yard.psiInv (cylMap q) := add_sub_cancel _ _
        rw [e, hg.right_inv, defZ_cylMap, mul_zero]
    · change 1 + Puffer.d0 ∈ Icc _ _
      constructor <;> linarith only [abs_le.mp hd, ht]
    · intro q
      exact time_error ei (tx _ _)

end Sky
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Sky.makeLab
  SmoothBranching.ADS.Sky.makeBearing

/-!
# From the history to spacetime

* The compact metric in a chart is precisely the one in Cartan recovery.
  Thus in the interior, wherever nonsingular, actual equations give
  vacuum with negative cosmological constant.
* On the wall, zero tangential variation of the Cartan connection
  (relative to pump) gives *exact* agreement of compact first forms.
* Thus we can certify a whole reversal as a reflecting vacuum spacetime,
  using also mild conditions (e.g., sliced metric) and properties of
  the pump marking.
* We show the mild conditions, and quantitative closeness for the cut.

Providers: `RecoverAPI`, `GlassAPI`, `SilverAPI`.
-/

section

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

sb_fix_matrix

namespace Action

/-! ## Recovery -/

open CEFE Adapter

/-- Formula in terms of solder. -/
lemma phaseMetric (x : Phase) : x.metric = pull (eta 4) x.solder := by
  rw [Phase.metric, ESU.eta_mink]
  rfl

lemma symm_unframe (f : ESU → Phase) (y : V 4 → ESU) (x : V 4) :
    (unframe y f x).IsSymm := by
  rw [unframe, phaseMetric]
  exact ((isSymm_eta 4).pull _).pull _

/-- Raw Cartan fields in the chart. -/
def raws (f : ESU → Phase) (y : V 4 → ESU) := rawPull y (toRaw f)

lemma raws_I (f : ESU → Phase) (y : V 4 → ESU) (x : V 4) :
    (raws f y x).I = ESU.I₀ (y x) := rfl

lemma raws_Ω (f : ESU → Phase) (y : V 4 → ESU) (x : V 4) :
    (raws f y x).I.Ω = ESU.z (y x) := by rw [raws_I]; rfl

variable [RawAPI]

lemma metric_raws (f : ESU → Phase) (y : V 4 → ESU) (x : V 4) :
    (raws f y x).metric = unframe y f x := by
  rw [raws, rawPull, pullRawAt_metric, Raw.metric, toRaw_cof, unframe, phaseMetric]
  rfl

variable {f : ESU → Phase} {y : V 4 → ESU} {x : V 4}

lemma cd_raws (hf : CmAt ESU ∞ f (y x)) (hy : CdAt (flat 4) ESU ∞ y x) :
    ContDiffAt ℝ ∞ (raws f y) x :=
  contDiffAt_rawPull le_rfl (by simpa using hy)
    (cmAt_toRaw le_rfl (by simpa using hf))

lemma cd_unframe (hf : CmAt ESU ∞ f (y x)) (hy : CdAt (flat 4) ESU ∞ y x) :
    ContDiffAt ℝ ∞ (unframe y f) x := by
  simpa only [metric_raws] using cd_rawmetric (cd_raws hf hy)

lemma physical (f : ESU → Phase) (y : V 4 → ESU) :
    (cap (raws f y)).physical = throat y f := by
  funext x
  change (raws f y x).I.Ω⁻¹ ^ 2 • (raws f y x).metric = _
  rw [raws_Ω, inv_pow, metric_raws, throat]

variable [GeoExterior] [TransformAPI]

/-- No equation assumed at chart singularities. -/
lemma exact_raws
    (hf : CmAt ESU 2 f (y x))
    (hy : CdAt (flat 4) ESU 2 y x)
    (he : residual f (y x) = 0)
    (hd : (unframe y f x).det ≠ 0) :
    Exact (raws f y) 1 x 0 where
  det := by
    rw [← metric_raws, Raw.metric, det_pull] at hd
    intro h
    exact hd (by rw [h, zero_pow (by decide), zero_mul])
  normEq := by rw [raws_I, GeoExterior.dot_I₀]
  eqn := by
    have hc : CmAt ESU 1 (toRaw f) (y x) := cmAt_toRaw (by simp) hf
    have h := unsplit_rawPull hy hc 0
    rw [pull₃_zero_current, (rawError_toRaw_eq_zero_iff hf).mpr he,
      (linear_pullRes _).map_zero] at h
    exact h

public theorem makeRecover [BridgeAPI] : RecoverAPI where
  vacuum {_} {t0 t f y x} hf hy ht hz hd := by
    have ht' : ∀ᶠ p in 𝓝 x, (y p).1 ∈ Ioo t0 t :=
      hy.continuousAt.fst.eventually (isOpen_Ioo.mem_nhds ht)
    have hz' : ∀ᶠ p in 𝓝 x, 0 < ESU.z (y p) :=
      hy.continuousAt.eventually
        ((ESU.cm_z (k := 1) _).continuousAt.eventually (lt_mem_nhds hz))
    have hd' := (cd_unframe (hf.smooth _) hy).continuousAt.matrix_det.eventually_ne hd
    have hy' : ∀ᶠ p in 𝓝 x, CdAt (flat 4) ESU 2 y p :=
      (hy.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually reg_flat ESU.reg (by simp)

    have he : ∀ᶠ p in 𝓝 x, Exact (raws f y) 1 p 0 := by
      filter_upwards [ht', hz', hd', hy'] with p pt pz pd py
      exact exact_raws ((hf.smooth _).of_le (by decide)) py
        (hf.actual _ ⟨Ioo_subset_Icc_self pt, pz.le⟩) pd
    have hu := cd_raws (hf.smooth _) hy
    have ho : (raws f y x).I.Ω ≠ 0 := by rw [raws_Ω]; exact hz.ne'
    have hric := (recover_vac (hu.of_le (by decide)) he ho).2
    rw [physical, mul_one] at hric
    rw [hric, neg_smul, neg_add_cancel]

end Action

/-! ## Tangential agreement -/

namespace Sky

open Action

section
open CEFE

/-- Legs matrix extracted from a Cartan-algebra-valued form. -/
def leg : Frm TAlg →L[ℝ] Mat 4 4 :=
  (show Frm TAlg →ₗ[ℝ] Mat 4 4 from {
    toFun := fun a => legsMat (legs a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }).toContinuousLinearMap

lemma solder_eq (x : Phase) : x.solder = leg (ESU.A₀ + x.a) := by rfl

lemma solder_sub (x y : Phase) : x.solder - y.solder = leg (x - y).a := by
  rw [solder_eq, solder_eq, ← map_sub, add_sub_add_left_eq_sub]
  rfl

lemma leg_pull (a : Frm TAlg) (P : Mat 4 4) : leg a * P = leg (pull₁ P a) := by
  change legsMat (legs a) * P = legsMat (legs (pull₁ P a))
  rw [legs_pull, legsMat_pull]
end

lemma edge_pull {p : ESU} {x y : Phase} {J : Mat 4 3}
    (h : Edge p (x - y)) (ht : tangent p * J = J) :
    pull x.metric J = pull y.metric J := by
  have he : x.solder * J = y.solder * J := by
    rw [← sub_eq_zero, ← Matrix.sub_mul, ← ht, ← Matrix.mul_assoc,
      solder_sub, leg_pull, h.vanishes, map_zero, Matrix.zero_mul]
  rw [phaseMetric, phaseMetric, ← pull_mul, ← pull_mul, he]

/-- A face parametrization is fixed by the mirror, so its derivative
(in frame components) is unchanged by the tangential projection. -/
lemma tangent_face {φ : cyl → ESU} {q : cyl}
    (hc : CdAt cyl ESU 1 φ q) (hf : ∀ x, ESU.z (φ x) = 0) :
    let J := ESU.coframe (φ q) * jac cyl ESU φ q
    tangent (φ q) * J = J := by
  intro J
  have hfix (x : cyl) := ESU.mirror_eq_self_iff.mpr (hf x)
  have he := jac_comp _ (ESU.cd_mirror _) hc
  rw [show ESU.mirror ∘ φ = φ from funext hfix] at he
  have hr : ESU.frame (φ q) * J = jac cyl ESU φ q := by
    dsimp only [J]
    rw [← Matrix.mul_assoc, ESU.frame_mul_coframe, Matrix.one_mul]
  have hJ : Reflection.rot4 (φ q).2 * J = J := by
    conv at he => rhs; rw [← hr, ← Matrix.mul_assoc, ESU.jac_mirror, hfix]
    change ESU.mirrorRot (φ q) * J = ESU.coframe (φ q) * jac cyl ESU φ q
    rw [Matrix.mul_assoc] at he
    rw [he, ← Matrix.mul_assoc (ESU.coframe _) (ESU.frame _), ESU.coframe_mul_frame, Matrix.one_mul]
  rw [tangent, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hJ,
    smul_add, ← add_smul]
  norm_num

/-- First form agrees on any map of the cylinder into the face. -/
lemma first_film [StagePt] {t₀ t : ℝ} {f : ESU → Phase} (hf : Book t₀ t f)
    {φ : cyl → V 4} {q : cyl} (hc : CdAt cyl (flat 4) 1 φ q)
    (hz : ∀ x, defZ (φ x) = 0) (ht : φ q 0 ≤ t) :
    pull (film f (φ q)) (jac cyl (flat 4) φ q) =
    pull (film pump (φ q)) (jac cyl (flat 4) φ q) := by
  have hz' (x : cyl) : ESU.z ((ESU.stereo.symm ∘ φ) x) = 0 := by
    rw [Function.comp_apply, ESU.z_stereo_symm, hz]
  have hJ := tangent_face ((ESU.cd_stereo_symm _).comp q hc) hz'
  rw [jac_comp _ (ESU.cd_stereo_symm _) hc, ← Matrix.mul_assoc] at hJ
  rw [film, unframe, film, unframe, ← pull_mul, ← pull_mul]
  exact edge_pull (hf.wall _ (by rwa [stereo_time]) (hz' q)) hJ

/-! ## Certification -/

open Years Ultra WGeo Wave

variable [Request] [Design] [Scene] [Pace]

section

variable [UIdx]

lemma timeline_open : RelOpen timeline tube :=
  (RelOpen.refl tube).inter_open (isOpen_Ioo.preimage (continuous_apply 0))

variable [Stage] [Yard] [Puffer] {f : ESU → Phase}

lemma basic [Adapter.RawAPI] (hf : Done f) (h : Clear f) :
    (hingeWall f).Basic ∞ timeline where
  low := by decide
  high := le_rfl
  isOpen := (Rep.open_iff (film f)).mpr timeline_open
  cdNear := cdNear_of_cd (cd_defZ _)
  transverse _ hx := jac_defZ_ne hx.2
  regularNear := by
    have hc : ContDiff ℝ ∞ (film f) :=
      contDiff_iff_contDiffAt.mpr fun x => cd_unframe (hf.smooth _) (ESU.cd_stereo_symm x)
    have ho : IsOpen {x | Sliced (film f x)} := by
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      exact hc.continuous.continuousAt.tendsto.eventually_sliced hx
        (Eventually.of_forall (symm_unframe _ _))
    exact ⟨_, fun x hx => h.sliced x hx,
      Rep.regular_of_sliced (film f) ho hc.contDiffOn (fun _ hx => hx)⟩

lemma einstein [RecoverAPI] (ht : Hours) (hf : Done f) (hb : (hingeWall f).Basic ∞ timeline) :
    (hingeWall f).g.Einstein (-3) ∞ (interior timeline) where
  toRegular := hb.phys
  ricci x hx := by
    have he : (hingeWall f).g.mat =ᶠ[𝓝 x] throat ESU.stereo.symm f := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      rw [throat, ESU.z_stereo_symm, Lor.mat, Wall.g_cone (hb.pos hy)]
      rfl
    rw [Mfd.ricci_flat, Coord.ricci_congr he, he.eq_of_nhds, neg_smul,
      ← add_eq_zero_iff_eq_neg]
    have hx' := interior_subset hx
    exact RecoverAPI.vacuum hf (ESU.cd_stereo_symm x)
      (by rw [stereo_time]; exact ⟨hx'.2.1, ht.within hx'⟩)
      (by rw [ESU.z_stereo_symm]; exact hb.pos hx)
      (hb.isMetricAt hx').det_ne

lemma conformal (b : Bearing) (hf : Done f) (h : Clear f)
    (q : cyl) (hq : unwind q ∈ timeline) :
    ∃ a : ℝ, 0 < a ∧ (hingeWall f).h.first cyl unwind q = a • cylMetric q := by
  have hr : |unwind q 0| ≤ Yard.reach :=
    (timeline_times hq).le.trans (le_trans (by gcongr; norm_num) b.hours.reach)
  have hc := (b.lab.cd q).of_le (by decide : 1 ≤ (∞ : ℕ∞ω))
  refine ⟨_, pow_pos (b.gauge.scale_pos (unwind q)) 2, ?_⟩
  change pull (film f _) _ = _
  rw [first_film hf hc b.lab.face (b.hours.within hq).le, h.matching _ hq]
  exact b.lab.metric _ q (Eventually.of_forall fun _ => ⟨b.lab.face _, b.lab.right _⟩) hc hr

lemma param (b : Bearing) (hf : Done f) (h : Clear f) :
    (hingeWall f).IsParam ∞ timeline (unwind ⁻¹' timeline) unwind where
  isOpen := by
    have ho := (timeline_open.preimage b.lab.cd.continuous.continuousOn
      (fun q (_ : q ∈ univ) => defZ_nonneg.mp (b.lab.face q).ge)).isOpen isOpen_univ
    rwa [univ_inter] at ho
  maps _ hq := ⟨hq, b.lab.face _⟩
  mark q _ := b.lab.right q
  cd := b.lab.cd.cdOn
  conformal := conformal b hf h
  time q hq := by
    obtain ⟨r, hr, he⟩ := conformal b hf h q hq
    refine ⟨?_, b.oriented q hq⟩
    rw [← bil_pull]
    change bil ((hingeWall f).h.first cyl unwind q) _ _ < _
    rw [he, smul_bil, bil_single, cylMetric_zero_zero, mul_neg_one, neg_lt_zero]
    exact hr

end

public theorem makeGlass [Adapter.RawAPI] [RecoverAPI] [Stage] [Yard] [Puffer] :
    GlassAPI where
  good {_} {f} b hf h :=
    { toBasic := basic hf h
      einstein := einstein b.hours hf (basic hf h)
      injOn := LeftInvOn.injOn (f₁' := unwind) fun x hx => b.lab.left x hx.2
      param_exists x hx := by
        have he := b.lab.left x hx.2
        exact ⟨_, _, param b hf h, Yard.mark x, by rw [mem_preimage, he]; exact hx.1, he⟩ }

end Sky

/-! ## Closeness to the pump

We now provide the mild conditions as well as the endpoint bounds.
The compact metric is a smooth function of spatial point and the
phase `a` field, agreeing with the background when that field is zero.
So the zeroth-order smallness guarantees sliced and vertical timelike.
Near the cut we directly compare jets using the reversal score controls;
on those bounded sets we have Lipschitz dependence.
-/

namespace Sky

open Action

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma leInf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- Special case: lipschitz bound in jets for a globally smooth function,
on a bounded set of inputs/jets. -/
lemma jnorm_post (k : ℕ) {g : F → G} (hg : ContDiff ℝ ∞ g) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : E → F} {x},
      ContDiffAt ℝ k u x → ContDiffAt ℝ k v x → jnorm k u x ≤ b → jnorm k v x ≤ b →
      jnorm k (g ∘ u - g ∘ v) x ≤ C * jnorm k (u - v) x := by
  obtain ⟨s, hs, hm, -⟩ := PDE.exists_secant_on (n := ⊤)
    isClosed_univ isOpen_univ subset_rfl hg.contDiffOn
  have hc : ContDiff ℝ k s := hs.of_le (leInf _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : F × F) b).bddAbove_image
    hc.continuous_jnorm.continuousOn
  have hb : 0 ≤ max 1 b := by positivity
  refine ⟨2 ^ k * (k.factorial * max 0 B * max 1 b ^ k), by positivity, ?_⟩
  intro u v x hu hv U V
  have he : (g ∘ u - g ∘ v) = fun y => (s ∘ fun z => (u z, v z)) y ((u - v) y) :=
    funext fun _ => hm _ trivial _ trivial
  have p : jnorm k (fun y => (u y, v y)) x ≤ b := by
    rw [jnorm_prodMk hu hv]; exact max_le U V
  have hp : (u x, v x) ∈ Metric.closedBall (0 : F × F) b := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (norm_le_jnorm _ (fun y => (u y, v y)) x) p
  have hBx : jnorm k s (u x, v x) ≤ max 0 B :=
    le_trans (hB (mem_image_of_mem _ hp)) (le_max_right ..)
  rw [he]
  refine (jnorm_clm_apply (hc.contDiffAt.comp x (hu.prodMk hv)) (hu.sub hv)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (jnorm_nonneg ..))
  refine (jnorm_comp hc.contDiffAt (hu.prodMk hv)).trans ?_
  gcongr
end

/-! ### Smooth formula for the film -/

open CEFE

abbrev Sheet := Frm TAlg

/-- Compact metric as a function of connection and spatial point. -/
def glint (p : Sheet × V 3) : Mat 4 4 :=
  pull (pull (eta 4) (leg (ESU.A₀ + p.1)))
    (ESU.frameJac ESU.stereo.symm (tx 0 p.2))

lemma cd_glint [GeoExterior] : ContDiff ℝ ∞ glint := by
  have h : ContDiff ℝ ∞ (ESU.frameJac ESU.stereo.symm) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      GeoExterior.contDiffAt_frameJac le_rfl (ESU.cd_stereo_symm x)
  exact (contDiff_const.pull (leg.contDiff.comp (contDiff_const.add contDiff_fst))).pull
    (h.comp (contDiff_const.tx contDiff_snd))

lemma frame_sp (x : V 4) :
    ESU.frameJac ESU.stereo.symm (tx 0 (sp x)) = ESU.frameJac ESU.stereo.symm x := by
  rw [← ESU.stereoSide_true]
  unfold ESU.frameJac ESU.coframe
  rw [ESU.jac_stereoSide_symm, ESU.jac_stereoSide_symm, ESU.stereoSide_symm,
    ESU.stereoSide_symm, sp_tx]

lemma film_eq (f : ESU → Phase) (x : V 4) :
    film f x = glint ((f (ESU.stereo.symm x)).a, sp x) := by
  rw [film, unframe, phaseMetric, solder_eq, glint, frame_sp]
  rfl

lemma glint_symm (p : Sheet × V 3) : (glint p).IsSymm :=
  ((isSymm_eta 4).pull _).pull _

lemma glint_empty (x : V 3) : glint (0, x) = bg (tx 0 x) := by
  have he : leg ESU.A₀ = 1 := by
    ext i j
    change (Pi.single j 1 : V 4) i = _
    rw [Pi.single_apply, Matrix.one_apply]
  dsimp only [glint]
  rw [add_zero, he, pull_one, ESU.frameJac, pull_mul, ← ESU.eta_mink]
  exact congrFun ESU.inChart_compact_stereo _

def Standing (g : Mat 4 4) : Prop :=
  Sliced g ∧ bil g (tx 1 0) (tx 1 0) < 0

lemma standing [GeoExterior] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Sheet, ‖a‖ < ε → ∀ x ∈ disk, Standing (glint (a,x)) := by
  suffices h : ∀ᶠ a in 𝓝 (0 : Sheet), ∀ x ∈ disk, Standing (glint (a,x)) by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp h
    exact ⟨ε, hε, fun a ha => h a (by rwa [Metric.mem_ball, dist_zero_right])⟩
  refine isCompact_disk.eventually_forall_of_forall_eventually fun x _ => ?_
  have hc : Tendsto glint (𝓝 (0,x)) (𝓝 (bg (tx 0 x))) :=
    glint_empty x ▸ cd_glint.continuous.continuousAt
  have ht := (hc.bil (tendsto_const_nhds (x := tx 1 0))
    (tendsto_const_nhds (x := tx 1 0))).eventually (gt_mem_nhds (time_bg _).1)
  exact (hc.eventually_sliced (sliced_bg _) (Eventually.of_forall glint_symm)).and ht

lemma sheen [GeoExterior] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Sheet, ‖a‖ < ε → ∀ p ∈ tube,
      ‖glint (a, sp p) - bg p‖ ≤ C * ‖a‖ := by
  obtain ⟨C, hc⟩ := (cd_glint.of_le (by decide)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact ((isCompact_closedBall 0 ε).prod isCompact_disk)
  refine ⟨C, C.coe_nonneg, fun a ha p hp => ?_⟩
  have hg : glint (0, sp p) = bg p := by rw [glint_empty, bg, bg, sp_tx]
  have hd := hc.dist_le_mul (a, sp p) ⟨Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le ha.le), hp⟩ (0, sp p) ⟨Metric.mem_closedBall_self hε.le, hp⟩
  have : dist (a, sp p) (0, sp p) = ‖a‖ := by simp [Prod.dist_eq]
  rwa [this, hg, dist_eq_norm] at hd

/-! ### Jet estimate -/

lemma jnorm_sp (k : ℕ) : ∃ B : ℝ, ∀ x ∈ tube, jnorm k sp x ≤ B := by
  have hc : Continuous (fun z : V 3 => jnorm k sp (tx 0 z)) :=
    contDiff_sp.continuous_jnorm.comp (continuous_const.tx continuous_id)
  obtain ⟨B, hB⟩ := isCompact_disk.bddAbove_image hc.continuousOn
  refine ⟨B, fun x hx => ?_⟩
  have h := jnorm_comp_add_right k sp (tx (x 0) 0) (tx 0 (sp x))
  rw [← tx_add, zero_add, add_zero, tx_sp] at h
  rw [← h]
  simp only [sp_add, sp_tx, add_zero]
  exact hB ⟨_, hx, rfl⟩

lemma stereo_mem (x : V 4) : x ∈ ESU.stereo.target := by rw [ESU.stereo_target]; trivial

lemma stereo_pos {x : V 4} (hx : x ∈ tube) : 0 ≤ ESU.z (ESU.stereo.symm x) :=
  (ESU.z_stereo_symm _).symm ▸ defZ_nonneg.mpr hx

lemma stereo_bound (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ tube, ∀ {f : ESU → E}, CmAt ESU k f (ESU.stereo.symm x) →
      jnorm k (f ∘ ESU.stereo.symm) x ≤ C * eNorm k f (ESU.stereo.symm x) := by
  obtain ⟨C, hC, h⟩ := ESU.exists_compare_stereo k E (by norm_num : (-1 : ℝ) < 0)
  exact ⟨C, hC, fun x hx _ hf => by
    simpa only [ESU.stereo.right_inv (stereo_mem x)] using (h _ (stereo_pos hx) _ hf).2⟩

def spliceInput : ((V 3 × Phase) × State) →L[ℝ] Sheet × V 3 :=
  (show _ →ₗ[ℝ] _ from {
    toFun := fun p => (p.1.2.a + p.2.vals.a, p.1.1)
    map_add' := fun _ _ => Prod.ext (add_add_add_comm ..) rfl
    map_smul' := fun c x => Prod.ext (smul_add c x.1.2.a x.2.vals.a).symm rfl
  }).toContinuousLinearMap

/-- For comparing with the pump, we express the compact metric as
a function of spatial point, pump value, and physical perturbation. -/
def splice := glint ∘ spliceInput

lemma splice_total [StagePt] (f : ESU → Phase) :
    film f = splice ∘ fun x => ((sp x, pump (ESU.stereo.symm x)), paper f (ESU.stereo.symm x)) := by
  funext x
  rw [film_eq]
  let q := ESU.stereo.symm x
  change _ = glint ((pump q).a + ((f q).a - (pump q).a), sp x)
  rw [add_sub_cancel]

lemma splice_base [StagePt] :
    film pump = splice ∘ fun x => ((sp x, pump (ESU.stereo.symm x)), 0) := by
  funext x
  rw [film_eq]
  change _ = glint ((pump (ESU.stereo.symm x)).a + 0, sp x)
  rw [add_zero]

lemma film_bound [GeoExterior] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [StagePt] (f : ESU → Phase), ∀ x ∈ tube,
      let p := ESU.stereo.symm x
      CmAt ESU k pump p → CmAt ESU k (paper f) p →
      eNorm k pump p ≤ 1 → eNorm k (paper f) p ≤ 1 →
      jnorm k (film f - film pump) x ≤ C * eNorm k (paper f) p := by
  obtain ⟨B, hB⟩ := jnorm_sp k
  obtain ⟨C, hC, hC'⟩ := stereo_bound k Phase
  obtain ⟨D, hD, hD'⟩ := stereo_bound k State
  have h : ContDiff ℝ ∞ splice := cd_glint.comp spliceInput.contDiff
  obtain ⟨A, hA, ha⟩ := jnorm_post (E := V 4) k h (max (max B C) D)
  refine ⟨A * D, by positivity, ?_⟩
  intro _ f x hx
  dsimp only
  intro hp hf bp bf
  let u := pump ∘ ESU.stereo.symm
  let v := paper f ∘ ESU.stereo.symm
  have hu : ContDiffAt ℝ k u x := cmAt_flat_iff.mp (hp.comp (M := flat 4) x (ESU.cd_stereo_symm x))
  have hv : ContDiffAt ℝ k v x := cmAt_flat_iff.mp (hf.comp (M := flat 4) x (ESU.cd_stereo_symm x))
  have hs := contDiff_sp.contDiffAt.prodMk hu
  have sb : jnorm k (fun y => (sp y, u y)) x ≤ max B C := by
    rw [jnorm_prodMk contDiff_sp.contDiffAt hu]
    exact max_le_max (hB x hx) ((hC' x hx hp).trans (mul_le_of_le_one_right hC.le bp))
  rw [splice_total f, splice_base, mul_assoc]
  have vb := hD' x hx hf
  have hz : ContDiffAt ℝ k (fun _ => (0 : State)) x := contDiffAt_const
  refine (ha (hs.prodMk hv) (hs.prodMk hz) ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ hA)
  · rw [jnorm_prodMk hs hv]
    exact max_le_max sb (vb.trans (mul_le_of_le_one_right hD.le bf))
  · rw [jnorm_prodMk hs hz, jnorm_const, norm_zero]
    exact max_le_max sb hD.le
  · have he : (fun y => ((sp y, u y), v y)) - (fun y => ((sp y, u y), 0)) =
        fun y => (0, v y) := funext fun y => Prod.ext (sub_self _) (sub_zero _)
    rw [he, jnorm_prodMk contDiffAt_const hv, jnorm_const, norm_zero,
      max_eq_right (jnorm_nonneg ..)]
    exact vb

/-! ### Application -/

open Ultra Camera Years WGeo

lemma film_framed {f : ESU → Phase} {g : Rep}
    (hf : ∀ p, (f p).metric = framed g p) :
    film f = g := by
  funext x
  have ht := stereo_mem x
  have hs := ESU.stereo.map_target ht
  have hz : ESU.z (ESU.stereo.symm x) ≠ -1 := by
    intro h
    exact ESU.mem_stereo.mp hs (by rw [h, add_neg_cancel])
  have hj := ESU.isChart_stereo.jac_right_inv hs
  rw [ESU.stereo.right_inv ht] at hj
  rw [film, unframe, hf, framed, ite_eq_right hz, ESU.stereo.right_inv ht, ← pull_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (ESU.frame _), ESU.frame_mul_coframe,
    Matrix.one_mul, hj, pull_one]

variable [Request] [Design] [Scene]

lemma pump_small [Stage] [StageOK] (k : ℕ) :
    Ev (∀ p, eNorm k pump p ≤ M ^ (0.483 : ℝ)) := by
  have h : Ev (∀ w : ↑(frWords 4 k), ∀ p, ‖Ederivs w.1 pump p‖ ≤ M ^ (0.483 : ℝ)) := by
    unfold Ev
    exact eventually_all.mpr fun w => StageOK.small w.1
  exact h.mono fun H p => frNorm_le_iff.mpr fun w hw => H ⟨w, mem_frWords.mpr hw⟩ p

lemma headroom (B C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Ev (M ^ (0.483 : ℝ) ≤ 1 ∧ M ^ (0.483 : ℝ) + N ^ (-kap) < ε ∧
      B * (M ^ (0.483 : ℝ) + N ^ (-kap)) ≤ d ∧
      m ^ (0.03 : ℝ) ≤ 1 ∧ C * m ^ (0.03 : ℝ) ≤ err) := by
  unfold N kap alpha err
  price [hε]

variable [Pace] [Stage] [Yard]

public theorem makeSilver [StageOK] [GeoExterior] [Soft.Geo.Match] [YardOK] :
    SilverAPI where
  clear := by
    obtain ⟨ε, hε, bound⟩ := standing
    obtain ⟨B, hB, shine⟩ := sheen hε
    obtain ⟨C, hC, jet⟩ := film_bound cost
    filter_upwards [StageOK.background, pump_small cost, Soft.Geo.Match.metric,
      YardOK.setup, headroom B C hε] with i hp bp hp' ys space
    obtain ⟨hm, hn, hd, hb, hc⟩ := space
    intro hours _ ht f paid
    have htime (x) (hx : x ∈ timeline) : ESU.stereo.symm x ∈ iSlab history :=
      ⟨show _ ∈ Icc _ _ from by
        rw [stereo_time, ht]
        exact ⟨(neg_neg_of_pos L_pos).le.trans (strip_begins.trans hx.2.1).le,
          (hours.within hx).le⟩, stereo_pos hx.1⟩
    have hs (x) (hx : x ∈ timeline) : Standing (film f x) ∧ ‖film f x - bg x‖ ≤ d := by
      rw [film_eq]
      let p := ESU.stereo.symm x
      suffices b : ‖(f p).a‖ ≤ M ^ (0.483 : ℝ) + N ^ (-kap) from
        ⟨bound _ (b.trans_lt hn) _ hx.1, (shine _ (b.trans_lt hn) _ hx.1).trans
          ((mul_le_mul_of_nonneg_left b hB).trans hd)⟩
      have b₁ : ‖(pump p).a‖ ≤ M ^ (0.483 : ℝ) :=
        calc _ ≤ ‖pump p‖ := le_max_left ..
             _ ≤ _ := (norm_le_frNorm ESU.frame cost pump p).trans (bp p)
      have b₂ : ‖(f p).a - (pump p).a‖ ≤ N ^ (-kap) :=
        (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (P_pos _).le)).trans
          (paid.point p (htime x hx))
      rw [norm_sub_rev] at b₂
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add b₁ b₂)
    have he (x) (hx : x ∈ timeline) : film pump =ᶠ[𝓝 x] Yard.g := by
      rw [film_framed hp']
      have h : |x 0| < Yard.span :=
        (timeline_times hx).trans_le (le_trans (by gcongr; norm_num) hours.span)
      exact (((continuous_apply 0).abs.continuousAt).eventually (gt_mem_nhds h)).mono
        fun y hy => ys.agrees y hy.le
    refine ⟨fun x hx => (he x hx).eq_of_nhds, fun x hx => (hs x hx).1.1,
      fun x hx => (hs x hx).1.2, fun x hx => (hs x hx).2, fun x hx => ?_⟩
    have hx' := reel_sub (hours.slab_sub hx)
    have bt : eNorm cost (paper f) (ESU.stereo.symm x) ≤ m ^ (0.03 : ℝ) := by
      refine frNorm_le_iff.mpr fun w hw =>
        paid.terminal ht _ ⟨?_, stereo_pos hx.1⟩ w (hw.trans (Nat.add_le_add_left (by decide) _))
      change _ ∈ Icc _ _
      rw [stereo_time]
      exact ⟨hx.2.1, (hours.within hx').le⟩
    rw [jnorm_congr (EventuallyEq.sub (EventuallyEq.refl _ _) (he x hx').symm)]
    exact (jet f x hx.1 ((hp.smooth _).of_le (leInf _))
      ((paid.regular _ (htime x hx')).of_le (leInf _))
      ((bp _).trans hm) (bt.trans hb)).trans
        ((mul_le_mul_of_nonneg_left bt hC).trans hc)

end Sky

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.makeRecover
  SmoothBranching.ADS.Sky.makeGlass
  SmoothBranching.ADS.Sky.makeSilver

/-!
# The reversal as a piece

Using the seed identification, identify a little initial strip of the
reversal wall solution with (an open part of) the launch. The image
contains the entire port: the identification is open, and closed across
port time since in time it is near-identity. Truncating at the port makes
the reversal a piece with the desired bottom; we apply with the results
on reading the history to get `PassageAPI`.
-/

section
namespace Sky

open _root_.Set _root_.Filter Ultra Years Camera Action WGeo Wave
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Normed

sb_fix_matrix

variable [Request] [Design]

namespace Portage

omit [Request] [Design] in
lemma tube_compact {s : Set ℝ} (h : IsCompact s) : IsCompact {x ∈ tube | x 0 ∈ s} := by
  have e : {x ∈ tube | x 0 ∈ s} = (fun x => tx x.1 x.2) '' (s ×ˢ disk) := by
    ext x
    refine ⟨fun hx => ⟨(x 0, sp x), ⟨hx.2, hx.1⟩, tx_sp x⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨tx_mem_tube.mpr hv.2, by dsimp only; rw [tx_zero]; exact hv.1⟩
  rw [e]
  exact (h.prod isCompact_disk).image (continuous_fst.tx continuous_snd)

/-! ### Strips across launch time -/

section
variable [Moment]

def start : Set (V 4) :=
  {p ∈ tube | |p 0 - r0| < r2}

def strait (a : ℝ) : Set (V 4) :=
  {p | |p 0 - r0| < a ∧ rad (sp p) ≤ π / 2}

abbrev dock := strait (2 * r2)

lemma start_time {p : V 4} (hp : p ∈ start) :
    p 0 ∈ Ioo (Strip.time (-1)) (Strip.time 6) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hp.2
  constructor <;> unfold Strip.time <;> linarith only [h₁, h₂]

lemma start_sub [Tempo] (h : Hours) : start ⊆ timeline :=
  fun _ hp => ⟨hp.1, (start_time hp).1, (start_time hp).2.trans
    (strip_ends.trans (by linarith only [h.long]))⟩

lemma abs_time {x : V 4} {a : ℝ} (h : |x 0 - r0| < a) :
    ∀ᶠ y in 𝓝 x, |y 0 - r0| < a :=
  (((continuous_apply 0).sub continuous_const).abs.continuousAt).eventually (gt_mem_nhds h)

lemma start_rel [Tempo] (h : Hours) : RelOpen start timeline := by
  refine ⟨start_sub h, fun x hx => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (abs_time hx.2).filter_mono nhdsWithin_le_nhds] with y hy ht
  exact ⟨hy.1, ht⟩

lemma convex_strait (a : ℝ) : Convex ℝ (strait a) := by
  intro x hx y hy s t hs ht h
  refine ⟨convex_ball r0 a hx.1 hy.1 hs ht h, ?_⟩
  rw [sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg hs, abs_of_nonneg ht]
  exact convex_Iic (π / 2) hx.2 hy.2 hs ht h

lemma dock_sub : dock ⊆ Launch.deck :=
  fun _ hp => ⟨hp.1.le.trans (by gcongr <;> [exact r2_pos.le; norm_num]), hp.2⟩

variable {z : Rep}
abbrev Valid (z : Rep) := ∀ p ∈ Launch.deck, Canvas.Valid 1 ∞ z p

lemma dock_local [Canvas.API] (hz : Valid z) : (Launch.port z).W.Local ∞ dock := by
  refine (Canvas.API.wall_good one_pos (by decide) le_rfl ?_ (fun x hx => hz x (dock_sub hx))).toLocal
  have b (x : V 4) : x ∈ Canvas.ball 1 ↔ rad (sp x) ≤ π / 2 := by
    simp only [Canvas.ball, mem_ofPred, one_mul]
  refine ⟨fun x hx => (b x).mpr hx.2, fun x hx => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (abs_time hx.1).filter_mono nhdsWithin_le_nhds] with y hy ht
  exact ⟨ht, (b y).mp hy⟩

variable [Tempo]

/-- Everything needed here about an identification. -/
structure Crossing (W : Wall (flat 4)) (z : Rep) (F : V 4 → V 4) : Prop where
  hours : Hours
  valid : Valid z
  solution : W.Local ∞ timeline
  temporal : W.h.TemporalOn (fun x : V 4 => x 0) timeline
  continuous : Continuous F
  embedding : W.Emb (Launch.port z).W ∞ start dock F
  near (x) : x ∈ start → |F x 0 - x 0| ≤ r2 / 100

namespace Crossing

variable {W : Wall (flat 4)} {F : V 4 → V 4} (h : Crossing W z F)

include h

lemma on_start : W.Local ∞ start := h.solution.mono (start_rel h.hours)

lemma maps : MapsTo F start dock := h.embedding.maps h.on_start.toBasic

lemma rel [Canvas.API] : RelOpen (F '' start) dock :=
  h.embedding.relOpen_image h.on_start.toBasic (dock_local h.valid).toBasic

lemma covers [Canvas.API] : (Launch.port z).S ⊆ F '' start := by
  let s := strait (r2 / 4)
  let k := {x ∈ tube | |x 0 - r0| ≤ r2 / 2}
  have hs : s ⊆ dock :=
    fun _ hx => ⟨hx.1.trans (by linarith only [r2_pos]), hx.2⟩
  have hk : k ⊆ start :=
    fun _ hx => ⟨hx.1, hx.2.trans_lt (half_lt_self r2_pos)⟩
  have closed : IsClosed (F '' k) :=
    ((tube_compact (isCompact_closedBall r0 (r2 / 2))).image h.continuous).isClosed
  have lift : s ∩ (F '' start) ⊆ F '' k := by
    rintro _ ⟨hy, x, hx, rfl⟩
    refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.near x hx), abs_lt.mp hy.1]
  have hx : tx r0 0 ∈ start :=
    ⟨tx_mem_tube.mpr (by simp [disk]), by simpa using r2_pos⟩
  have hsx : F (tx r0 0) ∈ s := by
    have ht := h.near _ hx
    rw [tx_zero] at ht
    exact ⟨ht.trans_lt (by linarith only [r2_pos]), (h.maps hx).2⟩
  intro b hb
  have hsb : b ∈ s := ⟨by rw [hb.1, sub_self, abs_zero]; exact div_pos r2_pos (by norm_num), hb.2⟩
  refine (convex_strait _).isPreconnected.induction₂'
    (fun x y => x ∈ F '' start → y ∈ F '' start)
    ?_ (fun _ _ _ _ _ _ u v p => v (u p)) hsx hsb (mem_image_of_mem _ hx)
  intro x _
  by_cases hxi : x ∈ F '' start
  · filter_upwards [nhdsWithin_mono x hs (h.rel.mem x hxi)] with y hy
    exact ⟨fun _ => hy, fun _ => hxi⟩
  · have hn := closed.isOpen_compl.mem_nhds (x := x) (fun e => hxi (image_mono hk e))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y hy hn
    exact ⟨fun e => (hxi e).elim, fun e => (hn (lift ⟨hy, e⟩)).elim⟩

end Crossing

/-! ### Truncating at launch

Cut the piece below by launch time pulled through the identification
(`core_iff`), and above at a convenient constant time.
Away from the lip, down-closure is immediate: except at the top,
we're taking a relative neighborhood; and time is temporal.
For Bottom we use coverage and invert the identification.
-/

def head (F : V 4 → V 4) (x : V 4) : Prop :=
  r0 + r2 / 2 ≤ x 0 ∨ r0 ≤ F x 0

def core (F : V 4 → V 4) : Set (V 4) :=
  reel ∩ {x | head F x}

def lip (F : V 4 → V 4) : Set (V 4) :=
  {x ∈ start | F x 0 = r0}

def alley (W : Wall (flat 4)) (F : V 4 → V 4) : Alley :=
  ⟨W, timeline, core F, lip F⟩

lemma core_sub {F : V 4 → V 4} : core F ⊆ timeline :=
  inter_subset_left.trans reel_sub

lemma extent {F : V 4 → V 4} (h : Hours) : slab ⊆ core F := by
  intro x hx
  exact ⟨h.slab_sub hx, Or.inl (le_trans (by linarith only [r0_small, r2_before]) (h.late _ hx.2))⟩

namespace Crossing

variable {W : Wall (flat 4)} {F : V 4 → V 4} (h : Crossing W z F)
include h

lemma seam : lip F ⊆ seamBand := by
  intro x hx
  refine ⟨hx.1.1, ?_⟩
  rw [← hx.2, abs_sub_comm]
  exact (h.near _ hx.1).trans (by linarith only [r2_pos])

lemma core_iff {x} (hx : x ∈ start) : x ∈ core F ↔ r0 ≤ F x 0 := by
  obtain ⟨b₁, b₂⟩ := abs_le.mp (h.near x hx)
  refine ⟨fun e => e.2.elim (fun a => ?_) id, fun a => ⟨⟨hx.1, ?_, ?_⟩, Or.inr a⟩⟩
  · linarith only [a, b₁, r2_pos]
  · linarith only [a, b₂, r2_pos]
  · exact ((start_time hx).2.trans strip_ends).le.trans (by linarith only [h.hours.long])

lemma down [Lor.PathTheory] {x} (hx : x ∈ core F \ lip F) : W.Down (core F) x := by
  rcases le_or_gt (x 0) (r0 + r2 / 2) with ht | ht
  · have hs : x ∈ start := ⟨hx.1.1.1, abs_lt.mpr (by
      constructor <;> linarith only [hx.1.1.2.1, ht, r2_pos])⟩
    have hu := ((h.core_iff hs).mp hx.1).lt_of_ne fun e => hx.2 ⟨hs, e.symm⟩
    refine ⟨core F, ?_, fun _ hy => hy.left_mem⟩
    have e : ∀ᶠ y in 𝓝 x, r0 < F y 0 :=
      ((continuous_apply 0).comp h.continuous).continuousAt.eventually (lt_mem_nhds hu)
    filter_upwards [h.on_start.isOpen.mem x hs, e.filter_mono nhdsWithin_le_nhds] with y hy hey
    exact (h.core_iff hy).mpr hey.le
  · refine ⟨timeline ∩ {y | r0 + r2 / 2 < y 0},
      inter_mem (h.solution.isOpen.mem x (core_sub hx.1)) ?_, fun y c => ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds
        ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht))
    · rcases eq_or_ne y x with rfl | hne
      · exact hx.1
      have u : y 0 < x 0 :=
        (c.mono inter_subset_left).temporal_lt h.solution.goodOn h.temporal hne
      have l : r0 + r2 / 2 < y 0 := c.left_mem.2
      exact ⟨⟨c.left_mem.1.1, by linarith only [l, r2_pos], u.le.trans hx.1.1.2.2⟩, Or.inl l.le⟩

lemma piece [Lor.PathTheory] [Canvas.API] :
    (alley W F).piece.Ok ∞ ∧ ∃ g, (alley W F).piece.Bottom ∞ (Launch.port z) g := by
  have d := dock_local h.valid
  have ok := Launch.port_ok h.valid
  obtain ⟨e, rfl, s, -, -, i⟩ := h.embedding.exists_oph h.on_start.toBasic d.toBasic
  have sub : (Launch.port z).S ⊆ e.target :=
    h.covers.trans ((e.mapsTo.mono_left s).image_subset)
  have eimage : e.symm '' (Launch.port z).S = lip e := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.covers hy
      rw [e.left_inv (s hx)]
      exact ⟨hx, hy.1⟩
    · intro hx
      exact ⟨_, ⟨hx.2, (h.maps hx.1).2⟩, e.left_inv (s hx.1)⟩
  constructor
  · refine ⟨by decide, ⟨_, h.solution, core_sub⟩, ?_, ⟨_, h.temporal.mono core_sub⟩,
      fun _ hx => (h.core_iff hx.1).mpr hx.2.ge, ?_, fun _ => h.down⟩
    · exact (tube_compact isCompact_Icc).inter_right
        ((isClosed_le continuous_const (continuous_apply 0)).union
          (isClosed_le continuous_const ((continuous_apply 0).comp h.continuous)))
    · change IsCompact (lip e)
      rw [← eimage]
      exact ok.compact.image_of_continuousOn (e.symm.continuousOn.mono sub)
  · refine ⟨e.symm, ok, ⟨_, _, d.mono h.rel, h.on_start, h.covers, i⟩, eimage, ?_⟩
    intro x hx
    have hl : e.symm x ∈ lip e := eimage ▸ mem_image_of_mem _ hx
    filter_upwards [e.open_target.mem_nhds (sub hx),
      (e.continuousAt_symm (sub hx)).eventually (abs_time hl.1.2)] with y hy ht
    intro hc
    have hs : e.symm y ∈ start := ⟨hc.1.1, ht⟩
    have h₁ := (h.core_iff hs).mp hc
    have h₂ := h.maps hs
    rw [e.right_inv hy] at h₁ h₂
    exact ⟨sub_nonneg.mpr h₁, fun a => ⟨sub_eq_zero.mp a, h₂.2⟩⟩

end Crossing

end

/-! ### A near-identity identification in launch coordinates -/

omit [Request] [Design] in
lemma polar_vertical {y : V 4} (hy : y ∈ polarToDisk.source) :
    jac (flat 4) (flat 4) polarToDisk y *ᵥ tx 1 0 = tx 1 0 := by
  let c := fun t => tx t (sp y)
  have e : c (y 0) = y := tx_sp y
  have d : HasFDerivAt polarToDisk (fderiv ℝ polarToDisk y) (c (y 0)) := by
    rw [e]
    exact ((contDiffAt_polarToDisk (k := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
  rw [jac_flat_mulVec]
  have c' : HasDerivAt c (tx 1 0) (y 0) := (hasDerivAt_id _).tx (hasDerivAt_const ..)
  refine (d.comp_hasDerivAt _ c').unique ?_
  have ec : polarToDisk ∘ c = fun t => tx t (sp (polarToDisk y)) := by
    funext t
    simp only [Function.comp_apply, polarToDisk_formula, c, tx_zero, sp_tx]
  rw [ec]
  exact (hasDerivAt_id _).tx (hasDerivAt_const ..)

section
variable [Moment]

structure Near (F : V 4 → V 4) : Prop where
  cd : ContDiff ℝ ∞ F
  small (y : V 4) (hy : y ∈ strait r2) :
    jnorm 1 (F ∘ polarToDisk - id) y ≤ r2 / 100

lemma source {y} (hy : y ∈ strait r2) : y ∈ polarToDisk.source :=
  mem_polarToDisk.mpr (hy.2.trans_lt (half_lt_self Real.pi_pos))

lemma polar {y} (hy : y ∈ strait r2) : polarToDisk y ∈ start :=
  ⟨(polarToDisk_tube (source hy)).mpr hy.2, by rw [polarToDisk_time]; exact hy.1⟩

lemma retrieve {x} (hx : x ∈ start) : ∃ y ∈ strait r2, polarToDisk y = x :=
  ⟨_, ⟨by rw [polarToDisk_symm_time]; exact hx.2, (polarToDisk_symm_tube x).mpr hx.1⟩,
   polarToDisk.right_inv (mem_polarToDisk_target x)⟩

namespace Near
variable {F : V 4 → V 4} (h : Near F)
include h

lemma time {x} (hx : x ∈ start) : |F x 0 - x 0| ≤ r2 / 100 := by
  obtain ⟨y, hy, rfl⟩ := retrieve hx
  rw [polarToDisk_time]
  exact (norm_le_pi_norm ((F ∘ polarToDisk - id : V 4 → V 4) y) 0).trans
    ((norm_le_jnorm ..).trans (h.small y hy))

lemma diff {y} (hy : y ∈ strait r2) : DifferentiableAt ℝ (F ∘ polarToDisk) y :=
  (h.cd.contDiffAt.comp y (contDiffAt_polarToDisk (source hy))).differentiableAt (by decide)

lemma gradient (y) (hy : y ∈ strait r2) :
    ‖fderiv ℝ (F ∘ polarToDisk - id) y‖ ≤ 1/2 := by
  rw [← norm_iteratedFDeriv_one]
  exact (jnorm_le_iff.mp (h.small y hy) _ le_rfl).trans (by linarith only [r2_before, r0_small])

lemma inj : InjOn F start := by
  intro x hx w hw e
  obtain ⟨y, hy, rfl⟩ := retrieve hx
  obtain ⟨z, hz, rfl⟩ := retrieve hw
  have est := (convex_strait _).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hv => (h.diff hv).sub differentiableAt_id) h.gradient hy hz
  simp only [Pi.sub_apply, Function.comp_apply, id_eq] at est
  rw [e, sub_sub_sub_cancel_left, norm_sub_rev] at est
  exact congrArg _ (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [est]))).symm

lemma jac_est {y} (hy : y ∈ strait r2) (v : V 4) :
    ‖(jac (flat 4) (flat 4) F (polarToDisk y) *
      jac (flat 4) (flat 4) polarToDisk y) *ᵥ v - v‖ ≤ 1/2 * ‖v‖ := by
  have est := (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (h.gradient y hy) (norm_nonneg _))
  rw [fderiv_sub (h.diff hy) differentiableAt_id, fderiv_id] at est
  rw [← jac_comp _ (cdAt_flat_iff.mpr (h.cd.contDiffAt.of_le (by decide)))
    (cdAt_flat_iff.mpr (contDiffAt_polarToDisk (source hy))), jac_flat_mulVec]
  exact est

lemma det {x} (hx : x ∈ start) : (jac (flat 4) (flat 4) F x).det ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := retrieve hx
  refine left_ne_zero_of_mul (b := (jac (flat 4) (flat 4) polarToDisk y).det) ?_
  rw [← Matrix.det_mul]
  intro e
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have est := h.jac_est hy v
  rw [hv', zero_sub, norm_neg] at est
  linarith only [est, norm_pos_iff.mpr hv]

lemma oriented {x} (hx : x ∈ start) : 0 < (jac (flat 4) (flat 4) F x *ᵥ tx 1 0) 0 := by
  obtain ⟨y, hy, rfl⟩ := retrieve hx
  have est := (norm_le_pi_norm _ 0).trans (h.jac_est hy (tx 1 0))
  rw [← Matrix.mulVec_mulVec, polar_vertical (source hy), Pi.sub_apply,
    tx_zero, Real.norm_eq_abs, norm_tx, norm_zero, norm_one, max_eq_left zero_le_one] at est
  linarith only [(abs_le.mp est).1]

end Near
end

/-! ### Identification via seed -/

section
variable [Scene] [UIdx]

lemma window {x} (hx : x ∈ start) : ESU.stereo.symm x ∈ Strip.window := by
  refine ⟨⟨(start_time hx).1.le, (start_time hx).2.le⟩, ?_⟩
  rw [ESU.z_stereo_symm]
  exact defZ_nonneg.mpr hx.1

variable [Dial] [Fleet] [Strip.Seed] [Launch.Decks] [Voyage] [Puffer] [Yard]

def traverse (w : Control) : V 4 → V 4 :=
  Strip.seam w ∘ ESU.stereo.symm

variable {w : Control}

lemma jac_traverse (hw : Strip.Window w) (x) :
    jac (flat 4) (flat 4) (traverse w) x = Strip.seamMat w (ESU.stereo.symm x) *
      (ESU.coframe (ESU.stereo.symm x) * jac (flat 4) ESU ESU.stereo.symm x) := by
  have e (p) : Strip.seamMat w p = jac ESU (flat 4) (Strip.seam w) p * ESU.frame p := by
    ext i j
    change mderiv ESU (Strip.seam w) p (Matrix.col (ESU.frame p) j) i = _
    rw [← jac_mulVec_flat]
    rfl
  rw [traverse, jac_comp _ (((hw.smooth _).cdAt (flat 4)).of_le (by decide))
    (ESU.cd_stereo_symm _), e, Matrix.mul_assoc, ← Matrix.mul_assoc (ESU.frame _),
    ESU.frame_mul_coframe, Matrix.one_mul]

variable [Pace]

lemma near (h : Hours) (hw : Strip.Window w) : Near (traverse w) where
  cd := contDiff_iff_contDiffAt.mpr fun x => cdAt_flat_iff.mp
    (((hw.smooth (ESU.stereo.symm x)).cdAt (flat 4)).comp (M := flat 4) x (ESU.cd_stereo_symm x))
  small y hy := by
    have b := hw.small _ (window (polar hy))
    rw [← polarToDisk_symm_apply, polarToDisk.left_inv (source hy)] at b
    have e : traverse w ∘ polarToDisk =ᶠ[𝓝 y] Strip.seam w ∘ ESU.exp := by
      filter_upwards [polarToDisk.open_source.mem_nhds (source hy)] with z hz
      have hz' : ESU.exp z ∈ ESU.stereo.source := hz.2
      rw [Function.comp_apply, traverse, Function.comp_apply, polarToDisk_apply,
        ESU.stereo.left_inv hz']
      rfl
    rw [jnorm_congr (e.sub (EventuallyEq.refl _ id))]
    exact b.trans h.width

variable [Stage] [Canvas.API] {f : ESU → Phase}

/-- Now with a good through solution extending the seed. We get the
identification from the Window. It is a physical isometry since the
history restricts to the seed; orientation follows by the near-identity
estimate on verticals. -/
lemma crossing (h : Hours) (hw : Strip.Window w)
    (v : Valid (Launch.launch w)) (hf : EqOn f (Strip.seed w) Strip.window)
    (c : Clear f) (g : (hingeWall f).Good ∞ timeline) :
    Crossing (hingeWall f) (Launch.launch w) (traverse w) := by
  have n := near h hw
  refine ⟨h, v, g.toLocal, ?_, n.cd.continuous, ?_, fun _ hx => n.time hx⟩
  · intro x hx
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_apply _ _ _ x), ?_⟩
    intro u hu hu'
    rw [jac_mulVec_line, mderiv_flat, (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
    exact (c.sliced x hx).causal_pos hu hu'
  let D := (Launch.port (Launch.launch w)).W
  have s := g.toBasic.mono (start_rel h)
  have d := (dock_local v).toBasic
  have omega (y) : D.Ω y = Canvas.factor 1 y := div_one _
  have maps : MapsTo (traverse w) start dock := by
    intro x hx
    refine ⟨?_, (hw.maps (window hx)).2⟩
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp (n.time hx), abs_lt.mp hx.2]
  have face {x} (hx : x ∈ start) :
      D.Ω (traverse w x) = 0 ↔ (hingeWall f).Ω x = 0 := by
    rw [omega]
    have u := hw.boundary _ (window hx)
    rw [ESU.z_stereo_symm] at u
    exact u
  have interior_maps : MapsTo (traverse w) (interior start) (interior dock) := by
    intro x hx
    have hx' := interior_subset hx
    have hn : 0 ≤ D.Ω (traverse w x) := d.isOpen.subset (maps hx')
    exact d.interior_iff.mpr ⟨maps hx', lt_of_le_of_ne hn (fun e =>
      (s.pos hx).ne' ((face hx').mp e.symm))⟩
  have mark : EqOn (D.mark ∘ traverse w) (hingeWall f).mark ((hingeWall f).face start) := by
    intro x hx
    have u := hw.mark _ (window hx.1) (by rw [ESU.z_stereo_symm]; exact hx.2)
    rw [ESU.stereo.right_inv (show x ∈ _ from (mem_polarToDisk_target x).1)] at u
    exact u
  have cd : Cd (flat 4) (flat 4) (∞ + 1) (traverse w) := by
    rw [show (∞ + 1 : ℕ∞ω) = ∞ by simp]
    exact fun _ => cdAt_flat_iff.mpr n.cd.contDiffAt
  refine
    { cdNear := ⟨_, isOpen_univ, subset_univ _, cd.cdOn⟩
      det := fun _ hx => n.det hx
      phys := ⟨isOpen_interior, interior_maps, cd.cdOn, ?_,
        fun _ hx => n.det (interior_subset hx)⟩
      face := fun _ hx => ⟨maps hx.1, (face hx.1).mpr hx.2⟩
      mark := mark
      injOn := n.inj }
  intro x hx
  have hx' := interior_subset hx
  have hy := interior_maps hx
  let a := (hingeWall f).g.cone x
  let b := (D.g.cone (traverse w x)).pull (jac (flat 4) (flat 4) (traverse w) x)
  have gb : b.Good := (d.phys.good _ hy).pull (n.det hx')
  have metric : a.g = b.g := by
    have e := hw.metric _ (window hx') (by rw [ESU.z_stereo_symm]; exact s.pos hx)
    rw [ESU.z_stereo_symm, ← hf (window hx')] at e
    dsimp only [a, b]
    rw [Wall.g_cone (s.pos hx), Cone.scale_g, Cone.pull_g, Wall.g_cone (d.pos hy), Cone.scale_g,
      omega, jac_traverse hw, pull_mul]
    change (defZ x ^ 2)⁻¹ • film f x = _
    rw [film, unframe, ← smul_pull, e]
    rfl
  change b = a
  rcases (s.phys.good _ hx).eq_or_reverse gb metric with e | e
  · exact e.symm
  have hu : a.time (tx 1 0) := ⟨c.vertical x (start_sub h hx'), zero_lt_one⟩
  rw [show a = b.reverse from e, Cone.reverse_time] at hu
  have neg : 0 < (jac (flat 4) (flat 4) (traverse w) x *ᵥ -(tx 1 0)) 0 := hu.2
  rw [Matrix.mulVec_neg, Pi.neg_apply, neg_pos] at neg
  exact False.elim ((n.oriented hx').not_gt neg)

lemma get_alley [RM.Primitive] [Lor.PathTheory] [GlassAPI] (h : Bearing)
    (hw : Strip.Window w) (v : Valid (Launch.launch w))
    (spine : BoundSpine (fullT + 2*L) f (Strip.seed w)) (c : Clear f) :
    ∃ y : Alley, y.Ok setting (Launch.launch w) := by
  have g := GlassAPI.good h spine.toBook c
  have hf : EqOn f (Strip.seed w) Strip.window :=
    fun _ hx => spine.agrees ⟨hx.1.2, hx.2⟩
  have cross := crossing h.hours hw v hf c g
  obtain ⟨ok, bottom⟩ := cross.piece
  refine ⟨alley (hingeWall f) (traverse w),
    g, rfl, ok, bottom, core_sub, extent h.hours, cross.seam, reel_sub, ?_, ?_, c.close, h.mark, ?_⟩
  · exact fun p hp => c.crude p (reel_sub hp)
  · exact fun p hp => ⟨c.vertical p (reel_sub hp), zero_lt_one⟩
  · exact fun q hq => ⟨_, ⟨h.clock q hq, h.lab.face q⟩, h.lab.right q⟩

end
end Portage

/-! ### Applying through the successful shots -/

public theorem makePassage [Scene] [Pace] [Puffer] [Yard] [Stage] [StageOK]
    [Dial] [Fleet] [Vessel] [Strip.Seed] [Launch.Decks] [RM.Primitive]
    [Spine] [Escape.Bounds] [Launch.DeckBase] [Strip.PortAPI] [BearingAPI]
    [SilverAPI] [GlassAPI] [Canvas.API] [Lor.PathTheory] :
    PassageAPI where
  setup := by
    refine ⟨setting, BearingAPI.bearing.mono fun h => h.prepared, ?_⟩
    intro _ _ _ _ _ _ endshot
    filter_upwards [BearingAPI.bearing, SilverAPI.clear, Strip.PortAPI.window,
      Launch.DeckBase.valid, StageOK.background, Escape.Bounds.valid, spine_actual,
      Primed.classical, GoodSpan.timeOK, GoodShot.course, endshot]
      with i bearing silver window valid back bounds spine score ok course last
    have ht := course.2.trans (duration_full (by rw [last]; norm_num))
    rw [ht] at spine
    refine Portage.get_alley bearing (window _ course.1) (valid _ course.1) spine.2
      (silver bearing.hours ht _ (bounds ok ?_ ?_))
    · exact fun p _ => graph_cm (spine.2.smooth.sub back.smooth) p
    · exact spine.1 ▸ score

end Sky
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.makePassage

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
