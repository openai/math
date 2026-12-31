module
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon

/-!
# The past lens

## Zoom limits and geometry for vanishing

Think of a camera with zoom trained
on the source pole at a remote echo into the past; imagine taking
a picture of where each piece of the physical-space model went.

Our trial background enjoys the wedge zoom theory, as a (very
partial) station. We relate the source pose, North pole and
physical model motion. The normal covector there will be key for
pulse derivatives; this covector makes the combination (`view`)
of displacement and velocity tests see a nonzero multiple of
the profile after differentiation (`symbol` here;
`whistle_cv` in `Vanishing`).

Then construct the limiting zoom lens on the physical model.
Along echoes into the past:

* `lens_cv`: the past move followed by comoving zoom (`snap`)
  converges through first derivatives to `lens`, on the complement
  of both pole rays. Here we use the C¹ wedge decoder.
* `viewWeight_cv`: convergence of the rescaled volume half density, by
  lens convergence and explicit zoom Jacobian.
* `confine`: confinement of supports from stability of local inversion
  for the limiting lens, and exact injectivity at finite stages.
* `signal_cv`: for a chosen extracting sequence (`Cur`), convergence
  of the rescaled transport matrix. Uses the sharp transport bounds
  and exponential angular approach to North.
* `signal_right`, `signal_left`: limiting matrix is an isomorphism
  on slow, with continuous inverse there.

All convergence assertions here allow drifting the input, for later
passage to limits of tests on compact subsets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab

set_option autoImplicit false
set_option synthInstance.maxSize 512

public section
noncomputable section

open scoped Est
open Set Filter Topology Cyl ER Wave
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate

variable (m : Lab)

@[expose] section
open scoped Price

/-- Only the alignment and optical structures matter for the zoom.
Other fields can be arbitrary. -/
def station : Station m.c where
  toCoreModel := m.T.toCoreModel
  par _ := ⟨0, 0, 0, 0, 0, 0, [], [], [], []⟩
  slots := m.T.slots
  profile := 0

private lemma wind_budget :
    (1 : ℕ∞) ≤ 10*m.c.N ∧
    (10 : ℕ∞)*m.c.N ≤ m.c.W := by
  have := m.ready.many
  have := m.good.source.many
  unfold Source.Config.W
  norm_cast
  omega

private lemma slots_high (t : ℝ) : CAt (10*m.c.N) m.T.slots t :=
  (m.good.slots t trivial).lower m.wind_budget.2

private lemma metric_high {x} (hx : x ∈ tube 1) : CAt (10*m.c.N) m.T.metric x :=
  (m.good.metric x hx).lower m.wind_budget.2

lemma winds : m.station.Winds where
  opt := m.opt
  rates := m.good.source
  many := by price only [m.ready.large]
  periodic := m.good.normal.periodic
  valid := m.good.normal.valid
  deriv := m.good.normal.deriv
  tracks := m.good.normal.tracks
  frame t _ := (m.slots_high t).fst
  reg _ hx := CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j =>
    CAt.pi_iff.mp (m.metric_high hx) s(i, j)

/-! ### The pole phase and its motion -/

def pole : Phase 3 := m.T.mark.z 0
def mass : ℝ := Ray.freq m.pole
def north : X 3 := m.T.mark.orbit.ang 0

abbrev center := m.pole.1

lemma pole_ne : m.pole.2 ≠ 0 :=
  fun h => (m.opt.mark.neg 0).ne (congrFun h _)

lemma mass_pos : 0 < m.mass := Ray.freq_pos.mpr m.pole_ne

lemma orbit_pole : m.T.mark.orbit.p 0 = m.pole := by
  unfold pole Mark.orbit
  simp [Mark.ray, Ray.dil]

lemma north_mem : m.north ∈ shell 3 := (m.ns.liftN 0).1

lemma north_ne : m.north ≠ 0 := shell_ne m.north_mem

lemma north_lift : m.lift 0 m.north = Ray.dir m.pole :=
  (m.ns.liftN 0).2.symm.trans (congrArg _ m.orbit_pole)

lemma north_pole : Ray.dil m.mass (m.lift 0 m.north) = m.pole := by
  rw [m.north_lift]; exact Ray.dil_dir _

lemma north_center : (m.lift 0 m.north).1 = m.center :=
  have h := congrArg Prod.fst m.north_pole; h

lemma center_ne : m.center ≠ 0 :=
  m.north_center ▸ m.pos_ne _ m.north_ne

lemma ang_center : ang m.center = m.north := rfl

lemma center_lift : Ray.dil m.mass (m.lift 0 m.center) = m.pole := by
  rw [← m.lift_ang, m.ang_center, m.north_pole]

lemma center_ball : ball 1 ∈ 𝓝 m.center :=
  mem_of_superset (band_open.mem_nhds (m.north_center ▸ m.pos_band 0 m.north_ne))
    (fun _ hx => hx.2.le.trans (by norm_num))

lemma Z_pole : ∃ y : X 3, y ≠ 0 ∧ m.Z true 0 y = m.pole := by
  refine ⟨m.mass • m.north, smul_ne_zero m.mass_pos.ne' m.north_ne, ?_⟩
  rw [m.Z_smul _ _ _ m.mass_pos, ← m.ang_center,
    m.Z_ang _ _ m.center_ne, m.unit_true, m.center_lift]

lemma move_pole (t) : m.move 0 t m.center = (m.T.mark.z t).1 := by
  obtain ⟨y, hy, e⟩ := m.Z_pole
  have seg := (m.seg 0 t m.north_ne).to_dil m.mass_pos
  rw [m.north_pole] at seg
  conv => lhs; unfold center; rw [← e, ← m.cotangent_position true _ _ hy, e]
  rw [m.traj_eq _ _ seg, ← m.orbit_pole,
    (m.ns.north.sol.mono (subset_univ _)).flow_eq]; rfl

/-! ### Reading physical derivatives

The first aligned spatial coordinate has gradient the negative pole
momentum, by normalization of the source pose. The moving pole is
fixed in this chart, and has the physical model velocity. Thus we
read the time derivative too, getting the full spacetime covector. -/

abbrev pose := m.T.pose 0

lemma valid_pose (t) : (m.T.pose t).Valid := m.good.normal.valid _

lemma slope_one : m.pose.slope = 1 := by
  have h := congrFun m.good.normal.pin 0
  exact h

lemma pose_ray (t) : m.T.mark.z t = (m.T.pose t).ray := by
  have h : m.T.mark.z t = Ray.dil m.pose.slope (m.T.pose t).ray := m.good.normal.tracks.ray _
  simpa only [m.slope_one, Ray.dil, one_smul, Prod.mk.eta] using h

lemma pose_position (t) : m.move 0 t m.center = (m.T.pose t).center := by
  rw [m.move_pole, m.pose_ray]; rfl

lemma fwd_center : m.pose.fwd focus = m.center := by
  have h := congrArg Prod.fst (m.pose_ray 0)
  exact h.symm

lemma back_center : m.pose.back m.center = focus := by
  rw [← m.fwd_center]; exact (m.valid_pose 0).back_fwd _

lemma spatial_pole :
    m.pole.2 = (jac m.pose.back m.center).tp.mv (-(X.cons 1 0)) := by
  rw [(m.valid_pose 0).back_jac, m.back_center]
  have h := congrArg Prod.snd (m.pose_ray 0)
  exact h

def normal := -m.pole.2

lemma spatial (v : X 3) :
    fderiv ℝ m.pose.back m.center v 0 = m.normal ⬝ᵥ v := by
  rw [dotProduct_comm, normal, m.spatial_pole, Mat.mv_neg, neg_neg, Mat.dot_tp_mv, jac_mv, X.dot_tail]
  simp

lemma normal_radial : m.normal ⬝ᵥ m.center ≠ 0 := by
  obtain ⟨y, hy, e⟩ := m.Z_pole
  rw [normal, neg_dotProduct, neg_ne_zero, dotProduct_comm]
  unfold center
  rw [← e]
  exact m.dot_Z_ne _ _ hy

lemma slots_reg (t : ℝ) : CAt 1 m.T.slots t :=
  (m.slots_high t).lower m.wind_budget.1

lemma metric_reg {x} (hx : x ∈ tube 1) : CAt 1 m.T.metric x :=
  (m.metric_high hx).lower m.wind_budget.1

lemma pose_reg (t : ℝ) : CAt 1 m.T.pose t := (m.slots_reg t).fst.fst

def align (p : ℝ × X 3) : X 3 := (m.T.pose p.1).back p.2

lemma align_reg : CAt 1 m.align (0, m.center) :=
  (((m.valid_pose 0).smooth_back m.center).lower le_top).comp
    (f := fun p => (m.T.pose p.1, p.2)) (0, m.center)
    (((m.pose_reg 0).comp (f := Prod.fst) (0, m.center) contDiffAt_fst).prodMk contDiffAt_snd)

def normalTime := m.p true 0 m.pole

lemma dSpace (v : X 3) :
    fderiv ℝ m.align (0, m.center) (0, v) 0 = m.normal ⬝ᵥ v := by
  have h := ((Moves.const m.center v (0:ℝ)).pair (Moves.id ..)).trans
    (Moves.of_diff (m.align_reg.diff le_rfl))
  exact (congrFun h.velocity 0).symm.trans (m.spatial v)

lemma dTime :
    fderiv ℝ m.align (0, m.center) (1, 0) 0 = m.normalTime := by
  have hu : Moves (fun t => m.move 0 t m.center) 0 1 m.center (m.vel 0 m.center) :=
    (Moves.of_deriv (m.vel_deriv 0 m.center_ne)).change (m.move_self 0 m.center_ne) rfl
  have hw := ((Moves.id ..).pair hu).trans (Moves.of_diff (m.align_reg.diff le_rfl))
  have e := hw.eq (Moves.const _ _ focus) (by
    filter_upwards with t
    dsimp only [align]
    rw [m.pose_position]
    exact (m.valid_pose t).back_fwd focus)
  have hz : m.normalTime = m.pole.2 ⬝ᵥ m.vel 0 m.center := by
    obtain ⟨y, hy, g⟩ := m.Z_pole
    unfold normalTime center
    rw [← g]; exact m.p_vel _ _ hy
  rw [show (1, 0) = (1, m.vel 0 m.center) - ((0:ℝ), m.vel 0 m.center) by ext <;> simp,
    map_sub, e, Pi.sub_apply, dSpace, Pi.zero_apply, zero_sub, normal, neg_dotProduct,
    neg_neg, hz]

/-- The seam view of a high frequency profile sees a nonzero scalar
factor (here precisely the mass of the pole phase). -/
lemma symbol :
    m.normal ⬝ᵥ m.vec m.L m.center + m.u m.L m.center * m.normalTime = m.mass := by
  have hv : m.vec m.L = m.vec 0 := by simpa only [zero_add] using m.vec_add 0
  have hu : m.u m.L = m.u 0 := by simpa only [zero_add] using m.u_add 0
  obtain ⟨y, hy, e⟩ := m.Z_pole
  have hd := m.disc_pos 0 m.pole_ne
  have hv' := m.vec_Z true 0 hy
  have hu' := m.u_Z true 0 hy
  rw [e] at hv' hu'
  rw [hv, hu, normal, neg_dotProduct, dotProduct_comm m.pole.2, normalTime, center, hv',
    neg_add_eq_sub, ← mul_sub]
  change _ * (m.p true 0 m.pole - m.p false 0 m.pole) = _
  rw [← m.disc_eq, hu', div_mul_cancel₀ _ hd.ne']; rfl

/-! ### The limiting lens

Launch `x` off the poles. Apply the physical model move towards the
past; then zoom about the source pole. Here we define the limiting
map directly from horizon labels. We first record its properties,
before proving zoom convergence.

On each horizon ray the map must use the decoded label. Radial
dilation then translates the first component, linearly in log radius
with nonzero slope. This gives an open embedding with image saturated
in the first component.
-/

/-- Domain of interest: punctured space minus both pole rays. -/
def sky : Set (X 3) :=
  {x | x ≠ 0 ∧ ang x ≠ m.south.ang 0 ∧ ang x ≠ m.north}

variable {x y : X 3}

lemma sky_open : IsOpen m.sky := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h, hs, hn⟩
  have ha := continuousAt_ang h
  filter_upwards [eventually_ne_nhds h, ha.eventually_ne hs, ha.eventually_ne hn] with y h hs hn
  exact ⟨h, hs, hn⟩

lemma sky_scale (hx : x ∈ m.sky) (r : ℝ) : Real.exp r • x ∈ m.sky := by
  refine ⟨smul_ne_zero (Real.exp_ne_zero _) hx.1, ?_⟩
  rw [ang_smul (Real.exp_pos _)]
  exact hx.2

abbrev zoom := m.station.zoom

lemma basin (hx : x ∈ m.sky) : m.zoom.Basin 0 (m.lift 0 x) :=
  (m.winds.basin_lift m.ns hx.1).mpr hx.2.1

def aim (x : X 3) : Phase 3 := m.zoom.label 0 0 (m.lift 0 x)

lemma aim_reg (hx : x ∈ m.sky) : CAt 1 m.aim x :=
  (m.winds.decodes.aim 0 (m.basin hx)).comp
    (f := fun x => (0, 0, m.lift 0 x)) x
    (by
      change CAt 1 _ _
      est; exact hx.1)

local notation "e₀" => (axis (X 3) 0)

private lemma axis0 : e₀ = X.cons 1 0 := X.cons_one_zero.symm

/-- Limit of depth times the past momentum length ratio. -/
def stretch (x : X 3) := -m.mass * (m.aim x).2 0

/-- Limit of radial power divided by depth. -/
def logSlope (x : X 3) :=
  m.radial 0 x / (m.stretch x * m.radial 0 m.center)

/-- Lens pitch: axial displacement per unit log radius. -/
def pitch (x : X 3) := m.logSlope x * (m.normal ⬝ᵥ m.center)

/-- Limiting zoomed position as a function of launch position. -/
def lens (x : X 3) :=
  (m.aim x).1 + (m.pitch x * m.b 0 x) • e₀

lemma stretch_pos (hx : x ∈ m.sky) : 0 < m.stretch x :=
  mul_pos_of_neg_of_neg (neg_lt_zero.mpr m.mass_pos) (m.basin hx).neg

lemma logSlope_pos (hx : x ∈ m.sky) : 0 < m.logSlope x :=
  div_pos (m.radial_pos 0 hx.1) (mul_pos (m.stretch_pos hx) (m.radial_pos 0 m.center_ne))

lemma pitch_ne (hx : x ∈ m.sky) : m.pitch x ≠ 0 :=
  mul_ne_zero (m.logSlope_pos hx).ne' m.normal_radial

lemma stretch_reg (hx : x ∈ m.sky) : CAt 1 m.stretch x :=
  contDiffAt_const.mul (CAt.pi_iff.mp (m.aim_reg hx).snd 0)

lemma pitch_reg (hx : x ∈ m.sky) : CAt 1 m.pitch x :=
  let h : CAt 1 (m.radial 0) x := by est; exact hx.1
  (h.div ((m.stretch_reg hx).mul contDiffAt_const)
    (mul_ne_zero (m.stretch_pos hx).ne' (m.radial_pos _ m.center_ne).ne')).mul contDiffAt_const

lemma lens_reg (hx : x ∈ m.sky) : CAt 1 m.lens x :=
  let h : CAt 1 (m.b 0) x := by est; exact hx.1
  (m.aim_reg hx).fst.add (((m.pitch_reg hx).mul h).smul contDiffAt_const)

lemma aim_scale (x : X 3) (r : ℝ) : m.aim (Real.exp r • x) = m.aim x := by
  rw [aim, m.lift_smul _ _ (Real.exp_pos _)]; rfl

lemma pitch_scale (x : X 3) (r : ℝ) : m.pitch (Real.exp r • x) = m.pitch x := by
  rw [pitch, logSlope, stretch, m.aim_scale, m.radial_smul _ _ (Real.exp_pos _)]; rfl

lemma lens_scale (hx : x ∈ m.sky) (r : ℝ) :
    m.lens (Real.exp r • x) = m.lens x + (m.pitch x * r) • e₀ := by
  rw [lens, m.aim_scale, m.pitch_scale, m.b_smul _ _ hx.1, lens, mul_add, add_smul]
  abel

lemma lens_translate (hx : x ∈ m.sky) (a : ℝ) :
    m.lens (Real.exp (a/m.pitch x) • x) = m.lens x + a • e₀ := by
  rw [m.lens_scale hx, mul_div_cancel₀ _ (m.pitch_ne hx)]

private lemma lens_tail (x : X 3) :
    X.tail (m.lens x) = m.station.horY 0 0 x := by
  rw [lens, axis0]; simpa using (show X.tail (m.aim x).1 = m.station.horY 0 0 x from rfl)

lemma lens_tail_ne (hx : x ∈ m.sky) : X.tail (m.lens x) ≠ 0 := by
  have hn : m.zoom.Basin 0 (m.lift 0 m.north) :=
    (m.winds.basin_lift m.ns m.north_ne).mpr
      (by rw [ang_of_mem m.north_mem]; exact m.ns.distinct 0)
  have e : m.station.horY 0 0 m.north = 0 := m.winds.horY_north _ _
  rw [m.lens_tail, ← e, ne_eq,
    m.winds.horY_inj 0 hx.1 m.north_ne (m.basin hx) hn,
    ang_of_mem m.north_mem]
  exact hx.2.2

lemma lens_inj : InjOn m.lens m.sky := by
  intro x hx y hy e
  have et := congrArg X.tail e
  rw [m.lens_tail, m.lens_tail,
    m.winds.horY_inj 0 hx.1 hy.1 (m.basin hx) (m.basin hy)] at et
  have eq : m.lift 0 x = m.lift 0 y := by rw [← m.lift_ang, et, m.lift_ang]
  obtain ⟨r, h⟩ : ∃ r, x = Real.exp r • y :=
    ⟨m.b 0 x - m.b 0 y, by
      conv => rhs; arg 2; rw [← m.exp_b 0 hy.1]
      rw [smul_smul, ← Real.exp_add, sub_add_cancel, ← eq, m.exp_b 0 hx.1]⟩
  rw [h, m.lens_scale hy, add_eq_left] at e
  have : r = 0 := by simpa [axis0, m.pitch_ne hy] using congrFun e 0
  rw [h, this, Real.exp_zero, one_smul]

lemma lens_radial (hx : x ∈ m.sky) :
    fderiv ℝ m.lens x x = m.pitch x • e₀ := by
  have h₁ : Moves (fun r => Real.exp r • x) 0 1 x x :=
    Moves.of_deriv ((Real.hasDerivAt_exp 0).smul_const x) |>.change (by simp) (by simp)
  have h₂ := h₁.trans (Moves.of_diff ((m.lens_reg hx).diff le_rfl))
  exact h₂.eq (by est <;> simp) (Eventually.of_forall (m.lens_scale hx))

lemma lens_bijective (hx : x ∈ m.sky) : Function.Bijective (fderiv ℝ m.lens x) := by
  suffices hs : Function.Surjective (fderiv ℝ m.lens x) from
    ⟨(fderiv ℝ m.lens x).toLinearMap.injective_iff_surjective.mpr hs, hs⟩
  intro w
  obtain ⟨v, hv⟩ := (m.winds.horY_bijective 0 hx.1 (m.basin hx)).2 w
  have he : X.tail (fderiv ℝ m.lens x v) = X.tail w := by
    rw [← X.fderiv_tail ((m.lens_reg hx).diff le_rfl), funext m.lens_tail, ← hv,
      X.fderiv_cons (differentiableAt_len hx.1) ((m.winds.horY_reg 0 hx.1 (m.basin hx)).diff le_rfl),
      X.tail_cons]
  refine ⟨v + ((w 0 - (fderiv ℝ m.lens x v) 0)/m.pitch x) • x, ?_⟩
  rw [map_add, map_smul, m.lens_radial hx, smul_smul, div_mul_cancel₀ _ (m.pitch_ne hx), axis0]
  exact X.ext_tail (by simp) (by simp [he])

lemma lens_map (hx : x ∈ m.sky) : map m.lens (𝓝 x) = 𝓝 (m.lens x) :=
  ((m.lens_reg hx).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (m.lens_bijective hx).2)

def fieldOfView : Set (X 3) := m.lens '' m.sky

def unproject : X 3 → X 3 := Function.invFunOn m.lens m.sky

lemma lens_mem (hx : x ∈ m.sky) : m.lens x ∈ m.fieldOfView := mem_image_of_mem _ hx

lemma lens_left (hx : x ∈ m.sky) : m.unproject (m.lens x) = x := m.lens_inj.leftInvOn_invFunOn hx

lemma unproject_cont {z} (hz : z ∈ m.fieldOfView) : ContinuousAt m.unproject z := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [ContinuousAt, m.lens_left hx, ← m.lens_map hx, tendsto_map'_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [m.sky_open.mem_nhds hx] with y hy
  exact (m.lens_left hy).symm

lemma field_open : IsOpen m.fieldOfView := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← m.lens_map hx]
  exact image_mem_map (m.sky_open.mem_nhds hx)

lemma field_translate {z} (hz : z ∈ m.fieldOfView) (a : ℝ) :
    z + a • e₀ ∈ m.fieldOfView := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨_, m.sky_scale hx _, m.lens_translate hx a⟩

/-! ### Convergence through one derivative with moving inputs

We first identify positions along the lifted null trajectories. There
is no further dynamical estimate here; we reuse the C¹ basin convergence
and invert the spatial dilation in the pose chart.
-/

open Wedge

variable {n : ℋ ℕ} {y' : ℋ (X 3)}

/-- Zoom depth. -/
def h (n : ℕ) : ℝ := Real.exp (m.κ * m.past n)

lemma hpos (n : ℕ) : 0 < m.h n := Real.exp_pos _

lemma past_bot (hn : Follows n atTop) : Follows (m.past n) atBot :=
  tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const' m.pos)

lemma h_cv (hn : Follows n atTop) : Cv (m.h n) 0 :=
  Real.tendsto_exp_atBot.comp ((m.past_bot hn).const_mul_atBot m.kpos)

lemma h_decay {a : ℝ} (hn : Follows n atTop) (ha : 0 < a) : Cv (m.h n ^ a) 0 := by
  have h := (m.h_cv hn).rpow_const (p := a) (.inr ha.le)
  rwa [Real.zero_rpow ha.ne'] at h

/-- Zoom coordinates at a past echo. -/
def locate (n : ℕ) (x : X 3) : X 3 :=
  dil m.T.v (m.h n)⁻¹ (m.pose.back x - focus)

lemma locate_inverse (n : ℕ) (x : X 3) :
    m.pose.fwd (focus + dil m.T.v (m.h n) (m.locate n x)) = x := by
  rw [locate, dil_dil_inv (m.hpos n), add_sub_cancel, (m.valid_pose 0).fwd_back]

/-- Past horizon point corresponding to the direction through x. -/
def target (n : ℕ) (x : X 3) := (m.lift 0 (m.turn 0 (m.past n) x)).1

lemma target_ang (n : ℕ) (hx : x ≠ 0) :
    ang (m.target n x) = m.turn 0 (m.past n) x := by
  rw [target, m.ang_lift _ (m.turn_ne _ _ hx),
    ang_of_mem (m.turn_mem _ _ hx)]

private def photo (n : ℕ) (x : X 3) : Phase 3 :=
  m.zoom.sample 0 0 (m.lift 0 x) (m.past n)

private lemma photo_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    CvJet 1 (m.photo n) y' m.aim x :=
  have h : CvJet 1 (fun x => ((0:ℝ), (0:ℝ), m.lift 0 x)) y'
      (fun x => ((0:ℝ), (0:ℝ), m.lift 0 x)) x :=
    CvJet.fixed (by est; exact hx.1) hy
  CvJet.comp (f := fun x => (0, 0, m.lift 0 x)) (f₀ := fun x => (0, 0, m.lift 0 x))
    (g := m.zoom.view (m.past n)) (g₀ := m.zoom.aim)
    (hf := h) (m.winds.decodes.cv (m.basin hx) h.val (m.past_bot hn))

private lemma zoom_slice (n : ℕ) :
    (fun x => X.tail (m.zoom.unchart (X.cons (m.past n) x))) = m.pose.back := by
  ext x
  change X.tail (Source.unchart m.T.pose _) _ = _
  simp [Source.unchart, Render.Trial.pose, m.per_past m.good.periodic, pose]

/-! Read past momentum from photo: unit past horizon momentum becomes
(after pose change) a vector with first component `amp`, tending to
`-1/mass`. After zoom, actual momentum has first component
`h * ratio * amp`. Thus `h*ratio` is available by division. -/

private def amp (x : X 3) : ℝ :=
  (jac m.pose.back x).inv.tp.mv (m.lift 0 x).2 0

private lemma image_pair (n : ℕ) (hx : x ≠ 0) :
    (m.photo n x).1 = m.locate n (m.target n x) ∧
    (m.photo n x).2 0 = m.h n * m.ratio 0 (m.past n) x * m.amp (m.target n x) := by
  have e : Ray.flow m.zoom.g 0 0 (m.past n) (m.lift 0 x) =
      Ray.dil (m.ratio 0 (m.past n) x) (m.lift 0 (m.turn 0 (m.past n) x)) := by
    change Ray.flow m.g .. = _
    rw [← m.traj_eq _ _ (m.seg _ _ hx), m.traj_lift _ _ hx, m.per_past m.lift_add]
  have d : depth m.zoom.b 0 (m.past n) = m.h n := by rw [depth, sub_zero]; rfl
  unfold photo Zoom.sample Zoom.read uncomPhase dilPhase sliceLift
  rw [e, d, m.zoom_slice]
  refine ⟨rfl, ?_⟩
  rw [amp, ← m.lift_ang _ (m.target n x), m.target_ang n hx]
  simp [Ray.dil, dil_first, Mat.mv_smul, target, mul_assoc]

private lemma amp_reg : CAt 1 m.amp m.center := by
  have hj : CAt 1 (jac m.pose.back) m.center :=
    jac_reg (((m.valid_pose 0).back_reg _).lower le_top)
  have hr : CAt 1 (m.lift 0) m.center := by est; exact m.center_ne
  exact CAt.pi_iff.mp ((hj.matInv ((m.valid_pose 0).back_det _).ne').tp.mv hr.snd) 0

private lemma amp_pole : m.mass * m.amp m.center = -1 := by
  have h : m.mass • (m.lift 0 m.center).2 = m.pole.2 := congrArg Prod.snd m.center_lift
  change (m.mass • ((jac m.pose.back m.center).inv.tp.mv (m.lift 0 m.center).2)) 0 = _
  rw [← Mat.mv_smul, h, m.spatial_pole, Mat.tp_inv, Mat.inv_mv_mv]
  · simp
  · rw [Mat.det_tp]
    exact ((m.valid_pose 0).back_det _).ne'

private lemma target_read (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    CvJet 1 (fun y => m.locate n (m.target n y)) y' (fun y => (m.aim y).1) x := by
  refine (m.photo_cv hn hx hy).fst.congr ?_ .rfl
  evt [hy.ev (eventually_ne_nhds hx.1)] with hne
  filter_upwards [eventually_ne_nhds hne] with z hz
  exact (m.image_pair n hz).1.symm

private lemma target_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    CvJet 1 (m.target n) y' (fun _ => m.center) x := by
  have h : CvJet 1 (fun y => dil m.T.v (m.h n) (m.locate n (m.target n y))) y'
      (fun _ => 0) x := by
    refine CvJet.pi fun i => ?_
    have hs := m.h_decay hn (m.good.source.weights.wt_mem i).1
    simpa only [zero_mul] using! (CvJet.const hs).mul ((m.target_read hn hx hy).apply i)
  have h' := ((CvJet.const (a := focus) cv_const).add h).smooth
    (((m.valid_pose 0).fwd_reg _).lower le_top)
  simpa only [Function.comp_def, m.locate_inverse, add_zero, m.fwd_center] using h'

private lemma cvj_div {a b : ℋ (X 3 → ℝ)} {a₀ b₀ : X 3 → ℝ}
    (ha : CvJet 1 a y' a₀ x) (hb : CvJet 1 b y' b₀ x) (hne : b₀ x ≠ 0) :
    CvJet 1 (fun y => a y / b y) y' (fun y => a₀ y / b₀ y) x := by
  exact (ha.prodMk hb).smooth (g₀ := fun p => p.1 / p.2)
    (contDiffAt_fst.div contDiffAt_snd hne)

lemma stretch_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    CvJet 1 (fun y => m.h n * m.ratio 0 (m.past n) y) y' m.stretch x := by
  have hne : m.amp m.center ≠ 0 :=
    right_ne_zero_of_mul (by rw [m.amp_pole]; norm_num)
  have hj : CvJet 1 (fun y => m.amp (m.target n y)) y' (fun _ => m.amp m.center) x :=
    (m.target_cv hn hx hy).smooth m.amp_reg
  refine (cvj_div ((m.photo_cv hn hx hy).snd.apply 0) hj hne).congr ?_ ?_
  · have ha : Ev (m.amp (m.target n y') ≠ 0) := hj.val.ev (eventually_ne_nhds hne)
    evt [ha, hj.uc 1 le_rfl, hy.ev (eventually_ne_nhds hx.1)] with ha hr h
    filter_upwards [hr.continuousAt.eventually_ne ha, eventually_ne_nhds h] with z hza hz
    rw [(m.image_pair n hz).2, mul_div_cancel_right₀ _ hza]
  · filter_upwards with z
    rw [stretch, eq_div_iff hne]
    linear_combination -(m.aim z).2 0 * m.amp_pole

lemma logSlope_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    CvJet 1 (fun y => m.scale 0 (m.past n) y / m.h n) y' m.logSlope x := by
  have h : CAt 1 (m.radial 0) m.center := by est; exact m.center_ne
  have h' : CAt 1 (m.radial 0) x := by est; exact hx.1
  refine (cvj_div (CvJet.fixed h' hy)
    ((m.stretch_cv hn hx hy).mul ((m.target_cv hn hx hy).smooth h))
    (mul_ne_zero (m.stretch_pos hx).ne' (m.radial_pos _ m.center_ne).ne')).congr ?_ .rfl
  evt [hy.ev (eventually_ne_nhds hx.1)] with hy'
  filter_upwards [eventually_ne_nhds hy'] with z hz
  change _ = _ / (_ * m.radial 0 (m.target n z))
  rw [← m.radial_ang _ (m.target n z), m.target_ang n hz, scale,
    m.per_past m.radial_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma scale_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.scale 0 (m.past n) y') 0 := by
  simpa only [mul_zero, div_mul_cancel₀ _ (m.hpos _).ne'] using!
    (m.logSlope_cv hn hx hy).val.mul (m.h_cv hn)

private lemma move_target (n : ℕ) (x : X 3) :
    m.move 0 (m.past n) x =
      Real.exp (m.scale 0 (m.past n) x * m.b 0 x) • m.target n x := by
  rw [move, m.per_past m.lift_add]; rfl

lemma move_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.move 0 (m.past n) y') m.center := by
  have hb : CAt 1 (m.b 0) x := by est; exact hx.1
  simpa only [m.move_target, zero_mul, Real.exp_zero, one_smul] using!
    (((m.scale_cv hn hx hy).mul (Cv.post hy hb.continuousAt)).rexp).smul (m.target_cv hn hx hy).val

/-! Extend from horizon to all radii. In the pose chart before zoom,
passing from `target` to `move` makes an increment of `h * windupSlope`;
after zoom, the respective components get a factor `h^(1-wt)` on the
slope (lemma `snap_radial`). Since slope extends smoothly to depth
zero, this gives the claimed lens formula in the C¹ limit.
-/

private def windup (p : ℝ × X 3) := m.pose.back (Real.exp p.1 • p.2)

private def windupSlope (p : ℝ × ℝ × X 3) :=
  slopeAt m.windup (0, p.2.2) (p.2.1, 0) p.1

private lemma windup_reg (p : ℝ × X 3) : CAt 2 m.windup p := by
  refine (((m.valid_pose 0).back_reg _).lower le_top).comp
    (f := fun p => Real.exp p.1 • p.2) p ?_
  change CAt 2 _ _; est

private lemma windupSlope_reg (p : ℝ × ℝ × X 3) : CAt 1 m.windupSlope p :=
  contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd.snd)
    (contDiffAt_snd.fst.prodMk contDiffAt_const) contDiffAt_fst
    (m.windup_reg _) (m.windup_reg _)

private lemma atLimit (a : ℝ) :
    m.windupSlope (0, a, m.center) 0 = a * (m.normal ⬝ᵥ m.center) := by
  have h : Moves (fun p : ℝ × X 3 => Real.exp p.1 • p.2)
      (0, m.center) (a, 0) m.center (a • m.center) := by est <;> simp
  have j : Moves m.windup (0, m.center) (a, 0) (m.pose.back m.center)
      (fderiv ℝ m.pose.back m.center (a • m.center)) :=
    h.trans (Moves.of_diff (((m.valid_pose 0).back_reg _).diff le_top))
  rw [windupSlope, slopeAt_zero, j.velocity, map_smul, Pi.smul_apply, m.spatial]; rfl

def snap (n : ℕ) (x : X 3) := m.locate n (m.move 0 (m.past n) x)

private lemma snap_radial (n : ℕ) (y : X 3) (i : Fin 3) :
    m.snap n y i = m.locate n (m.target n y) i +
      m.h n ^ (1 - Wedge.wt m.T.v i) * m.windupSlope
        (m.h n, m.scale 0 (m.past n) y / m.h n * m.b 0 y, m.target n y) i := by
  rw [windupSlope, slopeAt, ite_eq_right (m.hpos n).ne']
  simp only [windup, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_add,
    smul_zero, add_zero, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (m.hpos _).ne',
    Real.exp_zero, one_smul, ← m.move_target]
  simp only [snap, locate, dil_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Real.rpow_sub (m.hpos n), Real.inv_rpow (m.hpos n).le, Real.rpow_one]
  have hp := m.hpos n
  field_simp
  ring

/-- Lens convergence through one derivative, away from pole rays. -/
lemma lens_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    CvJet 1 (m.snap n) y' m.lens x := by
  have hb : CAt 1 (m.b 0) x := by est; exact hx.1
  have hs := ((CvJet.const (m.h_cv hn)).prodMk
    (((m.logSlope_cv hn hx hy).mul (CvJet.fixed hb hy)).prodMk
      (m.target_cv hn hx hy))).smooth (m.windupSlope_reg _)
  refine CvJet.pi fun i => ?_
  have hc : Cv (m.h n ^ (1 - Wedge.wt m.T.v i)) (e₀ i) := by
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [axis0, X.cons_succ, Pi.zero_apply, wt_succ]
      exact m.h_decay hn (sub_pos.mpr ((m.good.source.weights i).2.trans (by norm_num)))
  refine (((m.target_read hn hx hy).apply i).add
    ((CvJet.const hc).mul (hs.apply i))).congr ?_ ?_
  · evt []
    exact Eventually.of_forall (fun y => m.snap_radial n y i)
  · filter_upwards with y
    clear hc
    induction i using Fin.cases <;> simp [lens, pitch, axis0, m.atLimit]
    ring

/-- A small exponent for angular approach to North. -/
def sliver := (Finset.univ.inf' Finset.univ_nonempty (Wedge.wt m.T.v)) / 2

lemma sliver_pos : 0 < m.sliver :=
  half_pos ((Finset.lt_inf'_iff _).mpr fun i _ => (m.good.source.weights.wt_mem i).1)

lemma sliver_less (i : Fin 3) : m.sliver < Wedge.wt m.T.v i :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
    zero_le_two) (half_lt_self (m.good.source.weights.wt_mem i).1)

lemma target_fast {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 3 → E}
    (hf : CAt 1 f m.center)
    (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.h n ^ (-m.sliver) • (f (m.target n y') - f m.center)) 0 := by
  let z : ℋ (X 3) := m.pose.back (m.target n y')
  have hz : Cv z focus :=
    m.back_center ▸ Cv.post (m.target_cv hn hx hy).val ((m.valid_pose 0).back_reg _).continuousAt
  have hm : Cv (m.h n ^ (-m.sliver) • (z - focus)) 0 := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have ha := (m.h_decay hn (sub_pos.mpr (m.sliver_less i))).mul
      ((m.target_read hn hx hy).apply i).val
    rw [zero_mul] at ha
    refine Cv.congr_ev ha ?_
    evt []
    rw [locate, dil_apply, ← mul_assoc, Real.inv_rpow (m.hpos n).le,
      ← Real.rpow_neg (m.hpos n).le, ← Real.rpow_add (m.hpos n)]
    rw [show Wedge.wt m.T.v i - m.sliver + -Wedge.wt m.T.v i = -m.sliver by ring]
    rfl
  have hr : CAt 1 (f ∘ m.pose.fwd) focus :=
    (show CAt 1 f (m.pose.fwd focus) by rwa [m.fwd_center]).comp _
      (((m.valid_pose 0).fwd_reg _).lower le_top)
  simpa only [z, Function.comp_apply, (m.valid_pose 0).fwd_back, m.fwd_center, map_zero] using!
    (CvJet.secant (fun _ => CvJet.fixed hr) cv_const hz hm)

lemma turn_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.turn 0 (m.past n) y') m.north := by
  refine (Cv.post (m.target_cv hn hx hy).val (continuousAt_ang m.center_ne)).congr_ev ?_
  evt [hy.ev (eventually_ne_nhds hx.1)] with h
  exact m.target_ang n h

/-! ### The volume weight -/

/-- Volume exponent for half densities. -/
def μ := (1 + m.T.v.α 0 + m.T.v.α 1) / 2

/-- Limiting volume half-density for move, after normalization. -/
def viewWeight (x : X 3) := halfJac m.lens x / halfJac m.pose.back m.center

private lemma center_weight : 0 < halfJac m.pose.back m.center := by
  rw [halfJac, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  refine Real.sqrt_pos_of_pos (abs_pos.mpr ?_)
  exact ((m.valid_pose 0).back_det _).ne'

lemma viewWeight_pos (hx : x ∈ m.sky) : 0 < m.viewWeight x := by
  refine div_pos (Real.sqrt_pos_of_pos (abs_pos.mpr ?_)) m.center_weight
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  change (jac m.lens x).det ≠ 0
  refine Mat.det_ne_iff.mpr fun a b he => (m.lens_bijective hx).1 ?_
  rwa [jac_mv, jac_mv] at he

private lemma hj_cont {f : X 3 → X 3} (hf : CAt 1 f x) : ContinuousAt (halfJac f) x :=
  (ContinuousLinearMap.continuous_det.continuousAt.comp
    (hf.continuousAt_fderiv (by simp))).abs.sqrt

lemma viewWeight_cont (hx : x ∈ m.sky) : ContinuousAt m.viewWeight x :=
  (hj_cont (m.lens_reg hx)).div_const _

private lemma dil_weight {d : ℝ} (hd : 0 < d) (x : X 3) :
    halfJac (dil m.T.v d) x = d ^ m.μ := by
  have he : (fderiv ℝ (dil m.T.v d) x).toLinearMap.toMatrix' =
      Matrix.diagonal (fun i => d ^ Wedge.wt m.T.v i) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, fderiv_dil, dil_apply, Pi.single_apply, Matrix.diagonal_apply]
  rw [halfJac, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', he, Matrix.det_diagonal,
    Fin.prod_univ_succ, Fin.prod_univ_two,
    ← Real.rpow_add hd, ← Real.rpow_add hd,
    abs_of_pos (Real.rpow_pos_of_pos hd _), Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
  congr 1
  rw [wt_zero, wt_succ, wt_succ, αs_eq, μ]
  ring

private lemma snap_weight (n : ℕ) (hx : x ≠ 0) :
    halfJac (m.snap n) x = m.h n ^ (-m.μ) * halfJac (m.move 0 (m.past n)) x *
      halfJac m.pose.back (m.move 0 (m.past n) x) := by
  let f (y : X 3) := m.pose.back y - focus
  change halfJac ((dil m.T.v (m.h n)⁻¹ ∘ f) ∘ _) x = _
  have hf : DifferentiableAt ℝ f (m.move 0 (m.past n) x) :=
    (((m.valid_pose 0).back_reg _).diff le_top).sub_const _
  have hg := (dil_reg m.T.v (m.h n)⁻¹ (f (m.move 0 (m.past n) x))).diff le_top
  rw [halfJac_comp (m.move_diff _ _ hx) (hg.comp _ hf), halfJac_comp hf hg,
    m.dil_weight (inv_pos.mpr (m.hpos n)), Real.inv_rpow (m.hpos n).le,
    ← Real.rpow_neg (m.hpos n).le, mul_right_comm]
  simp only [halfJac, f, fderiv_sub_const]

lemma viewWeight_cv (hn : Follows n atTop) (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.h n ^ (-m.μ) * halfJac (m.move 0 (m.past n)) y') (m.viewWeight x) := by
  have hs : Cv (halfJac (m.snap n) y') (halfJac m.lens x) :=
    (Cv.post ((m.lens_cv hn hx hy).fderiv_cv le_rfl)
      ContinuousLinearMap.continuous_det.continuousAt).abs.sqrt
  have ht := Cv.post (m.move_cv hn hx hy)
    (hj_cont (((m.valid_pose 0).back_reg _).lower le_top))
  refine Cv.congr_ev (hs.div ht m.center_weight.ne') ?_
  evt [hy.ev (eventually_ne_nhds hx.1), ht.ev (eventually_ne_nhds m.center_weight.ne')] with ha hb
  simp only [Pi.div_apply]
  rw [m.snap_weight n ha, mul_div_cancel_right₀ _ hb]

lemma viewWeight_scale (hx : x ∈ m.sky) (a : ℝ) :
    m.viewWeight (Real.exp a • x) = Real.exp (-(3/2) * a) * m.viewWeight x := by
  have ht : Cv (Real.exp (3/2 * (m.scale 0 (m.past Cur.n) x - 1) * a))
      (Real.exp (-(3/2)*a)) := by
    simpa using! (((m.scale_cv follows_n hx cv_const).sub_const 1).const_mul (3/2) |>.mul_const a).rexp
  refine tendsto_nhds_unique (m.viewWeight_cv follows_n (m.sky_scale hx a) cv_const)
    (Cv.congr_ev (ht.mul (m.viewWeight_cv follows_n hx cv_const)) ?_)
  evt []
  rw [m.move_jac_smul _ _ _ hx.1, mul_left_comm]

/-! ### Confinement of preimages -/

lemma unproject_mem {z} (hz : z ∈ m.fieldOfView) :
    m.unproject z ∈ m.sky := by
  obtain ⟨x, hx, rfl⟩ := hz
  rwa [m.lens_left hx]

lemma back_mem {K} (hs : K ⊆ m.fieldOfView) : m.unproject '' K ⊆ m.sky :=
  image_subset_iff.mpr fun _ hz => m.unproject_mem (hs hz)

lemma back_compact {K} (hc : IsCompact K) (hs : K ⊆ m.fieldOfView) :
    IsCompact (m.unproject '' K) :=
  hc.image_of_continuousOn fun _ hz => (m.unproject_cont (hs hz)).continuousWithinAt

/-- Points which zoom to a given compact set in the lens image are
near center, and move forward to a common compact set off pole rays. -/
lemma confine (hn : Follows n atTop) {B V : Set (X 3)}
    (hc : IsCompact B) (hB : B ⊆ m.fieldOfView) (hV : V ∈ 𝓝 m.center) :
    ∃ K, IsCompact K ∧ K ⊆ m.sky ∧ m.unproject '' B ⊆ K ∧
      Ev (∀ y, m.locate n y ∈ B → y ∈ V ∧ m.move (m.past n) 0 y ∈ K) := by
  obtain ⟨K, hk, hi, hK⟩ := exists_compact_between
    (m.back_compact hc hB) m.sky_open (m.back_mem hB)
  refine ⟨K, hk, hK, hi.trans interior_subset, Ev.forall_iff.mpr fun y =>
    Ev.imp_iff.mpr fun hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := exists_cv_mem hc hy
  obtain ⟨x, hx, rfl⟩ := hB hz
  obtain ⟨u, hu, he⟩ := CvJet.exists_cv_preimage (fun _ => m.lens_cv hn hx)
    (m.lens_bijective hx).2 hyz
  have hk' : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
    (hi ⟨_, hz, m.lens_left hx⟩)
  have huv : Ev (m.move 0 (m.past n) u ∈ V) := (m.move_cv hn hx hu).eventually hV
  have huk : Ev (u ∈ K) := hu.eventually hk'
  evt [he, huv, huk]
  have e : y = m.move 0 (m.past n) u := by
    unfold snap at he
    rw [← m.locate_inverse n y, ← he, m.locate_inverse]
  rw [e, m.move_inv _ _ (hK huk).1]
  exact ⟨huv, huk⟩

end

/-! ## The matrix signal

For our chosen sequence of past echoes, take the limit of normalized
level-r transport towards present. We need convergence for varying
inputs, but not convergence of angular derivatives here. Indeed the
angle approaches North exponentially for nearby inputs, so differences
of the step matrices are exponentially small deep in the past; meanwhile
the full normalized subproducts are bounded.

On the slow subspace we get an inverse for free by compactness, using
the sharp gain bound also in reverse.
-/

variable {x : X 3} {y' : ℋ (X 3)}

private def relay (j k : ℕ) (x : X 3) : EndR :=
  m.normU (m.past j) (m.past k) (m.turn 0 (m.past j) x)

private lemma relay_join (hx : x ≠ 0) (i j k : ℕ) :
    m.relay j k x * m.relay i j x = m.relay i k x := by
  unfold relay
  rw [← m.turn_trans _ (m.past i) (m.past j) hx,
    m.norm_trans _ _ _ (m.turn_ne _ _ hx)]

private lemma relay_self (hx : x ≠ 0) (j : ℕ) : m.relay j j x = 1 :=
  m.norm_self _ (m.turn_ne _ _ hx)

private lemma relay_step (hx : x ≠ 0) (j : ℕ) :
    m.relay (j+1) j x = m.normU 0 m.L (m.target (j+1) x) := by
  rw [← m.norm_ang _ _ (m.target (j+1) x), m.target_ang _ hx,
    ← m.norm_shift 0 m.L (j+1) (m.turn_ne _ _ hx), zero_add,
    show m.L + m.past (j+1) = m.past j by rw [m.past_succ]; ring]
  rfl

private lemma bounded_cv {v : ℋ EndR} {C : ℝ} (h : Ev (‖v‖ ≤ C)) :
    ∃ w, Cv v w := by
  obtain ⟨w, _, hw⟩ := exists_cv_mem (x := v) (isCompact_closedBall 0 C)
    (by evt [h]; simpa)
  exact ⟨w, hw⟩

private lemma relay_compact (hy : Ev (y' ≠ 0)) {j k : ℋ ℕ} (h : Ev (k ≤ j)) :
    ∃ A, Cv (m.relay j k y') A := by
  obtain ⟨C, hC, hb⟩ := m.norm_est
  refine bounded_cv (C := C) ?_
  evt [hy, h]
  have hp : m.past j ≤ m.past k :=
    neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast h) m.pos.le)
  exact ((hb _ _ _ (m.turn_ne _ _ hy)).2 hp).2

/-- Variation of a single echo matrix is infinitesimal, even times
a small power of inverse depth. By exponential approach in the deep
past, by continuity at any fixed echo. -/
private lemma step_small (hx : x ∈ m.sky) (hy : Cv y' x) (k : ℋ ℕ) :
    Cv (m.h (k+1) ^ (-m.sliver) • (m.relay (k+1) k y' - m.relay (k+1) k x)) 0 := by
  by_cases hk : Follows (k+1) atTop
  · have hr := m.norm_reg 0 m.L m.center_ne
    have hd := (m.target_fast hr hk hx hy).sub (m.target_fast hr hk hx cv_const)
    rw [sub_zero] at hd
    refine Cv.congr_ev hd ?_
    evt [hy.ev (eventually_ne_nhds hx.1)] with h
    simp only [m.relay_step h, m.relay_step hx.1,
      ← smul_sub, sub_sub_sub_cancel_right]
  · have hkt : ¬ ∀ j, Ev (j ≤ k+1) := fun hj => hk (tendsto_atTop.2 hj)
    obtain ⟨j, hj⟩ := not_forall.mp hkt
    obtain ⟨i, _, hi⟩ := exists_cv_mem (x := k) (finite_Iic j).isCompact
      (by evt [Ev.not_iff.mpr hj] with h; exact mem_Iic.mpr (by omega))
    have hr : ContinuousAt (m.relay (i+1) i) x :=
      (m.norm_reg _ _ (m.turn_ne _ _ hx.1)).continuousAt.comp
        (show CAt 1 _ _ by est; exact hx.1).continuousAt
    have hd := ((Cv.post hy hr).sub_const (m.relay (i+1) i x)).const_smul
      (m.h (i+1) ^ (-m.sliver))
    rw [sub_self, smul_zero] at hd
    refine Cv.congr_ev hd ?_
    evt [show Ev (k = i) from hi.ev (p := (· = i)) (by simp)] with h
    simp [h]

/-- Variation with input is thus infinitesimal for any number of steps.
Telescope: step error between bounded prefix and suffix. -/
private lemma relay_small (hx : x ∈ m.sky) (hy : Cv y' x) (n : ℋ ℕ) :
    Cv (m.relay n 0 y' - m.relay n 0 x) 0 := by
  have hn := hy.ev (eventually_ne_nhds hx.1)
  let F : ℋ (ℕ → EndR) := fun k => m.relay k 0 y' * m.relay n k x
  have step (k : ℋ ℕ) (hk : Ev (k < n)) :
      Cv (m.h (k+1) ^ (-m.sliver) • (F (k+1) - F k)) 0 := by
    obtain ⟨_, ha⟩ := m.relay_compact hn (show Ev (0 ≤ k) by simp)
    obtain ⟨_, hb⟩ := m.relay_compact (Ev.const_iff.mpr hx.1) (show Ev (k+1 ≤ n) from hk)
    have hd := (ha.mul (m.step_small hx hy k)).mul hb
    rw [mul_zero, zero_mul] at hd
    refine Cv.congr_ev hd ?_
    evt [hn]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, m.relay_join hn, sub_mul]
    rw [mul_assoc _ (m.relay _ _ x), m.relay_join hx.1]
  -- Geometric summation, as a tail bound for the telescope
  let w (k : ℕ) := m.h k ^ (-m.sliver)
  let Q := Real.exp (m.κ * m.L * m.sliver)
  have qp : 1 < Q := Real.one_lt_exp_iff.mpr (mul_pos (mul_pos m.kpos m.pos) m.sliver_pos)
  have shift (k) : Q * w k = w (k+1) := by
    unfold Q w h
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, m.past_succ]
    congr 1; ring
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have dp : 0 < Q*ε - ε := sub_pos.mpr (lt_mul_of_one_lt_left he qp)
  have we : Ev (∀ k < n, ‖w (k+1) • (F (k+1) - F k)‖ < Q*ε - ε) :=
    Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => by
      simpa only [dist_zero_right] using! (step k hk).ev (Metric.ball_mem_nhds _ dp)
  evt [we, hn]
  have tail (k : ℕ) (hk : k ≤ n) : ‖w k • (F n - F k)‖ < ε := by
    induction hk using Nat.decreasingInduction with
    | self => simpa
    | @of_succ k hk ih =>
      refine (mul_lt_mul_iff_right₀ (zero_lt_one.trans qp)).mp ?_
      rw [← norm_smul_of_nonneg (zero_lt_one.trans qp).le, smul_smul, shift,
        ← sub_add_sub_cancel (F n) (F (k+1)) (F k), smul_add, ← add_sub_cancel ε (Q*ε)]
      exact (norm_add_le ..).trans_lt (add_lt_add ih (we k hk))
  simpa [F, w, h, past, m.relay_self hn, m.relay_self hx.1] using tail 0 (Nat.zero_le _)

/-! Pass to the limit, forwards, then backwards on the slow component.
The latter limit exists by boundedness plus algebraic uniqueness:
each `Z` we get must be a two-sided inverse on slow (and zero on fast).
-/

private lemma zero_past : m.past 0 = 0 := by simp [past]

private def rewind (n : ℕ) (x : X 3) := m.relay 0 n x * m.P x

private lemma rewind_eq (hx : x ≠ 0) (n) :
    m.rewind n x = m.P (m.turn 0 (m.past n) x) * m.relay 0 n x := by
  rw [rewind, relay, m.zero_past, m.turn_self _ hx, m.norm_ang,
    ← m.projAt_past n (m.turn_ne _ _ hx)]
  exact m.norm_proj _ _ hx

private def incoming (x : X 3) : EndR :=
  limUnder (curU : Filter Cur) (fun i => m.relay i.n 0 x)

private lemma incoming_cv (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.relay Cur.n 0 y') (m.incoming x) := by
  obtain ⟨A, hA⟩ := m.relay_compact (Ev.const_iff.mpr hx.1) (show Ev (0 ≤ Cur.n) by simp)
  rw [incoming, hA.limUnder_eq]
  simpa using! (m.relay_small hx hy Cur.n).add hA

private def outgoing (x : X 3) : EndR :=
  limUnder (curU : Filter Cur) (fun i => m.rewind i.n x)

private structure Paired (x : X 3) (Z : EndR) : Prop where
  right : m.incoming x * Z = m.P x
  left : Z * m.incoming x = m.P m.north
  proj : Z * m.P x = Z

private lemma paired_cv (hx : x ∈ m.sky) (hy : Cv y' x) :
    ∃ Z, m.Paired x Z ∧ Cv (m.rewind Cur.n y') Z := by
  have hn := hy.ev (eventually_ne_nhds hx.1)
  obtain ⟨Z, hZ⟩ : ∃ Z, Cv (m.rewind Cur.n y') Z := by
    obtain ⟨C, _, hb⟩ := m.norm_est
    refine bounded_cv (C := C) ?_
    evt [hn]
    rw [rewind, relay, m.zero_past, m.turn_self _ hn, m.norm_ang]
    exact (hb _ _ _ hn).1
  have hi := m.incoming_cv hx hy
  have hp := Cv.post hy (m.proj_cont hx.1)
  refine ⟨Z, ⟨?_, ?_, ?_⟩, hZ⟩
  · refine tendsto_nhds_unique (hi.mul hZ) (hp.congr_ev ?_)
    evt [hn]
    rw [rewind, ← mul_assoc, m.relay_join hn, m.relay_self hn, one_mul]
  · refine tendsto_nhds_unique (hZ.mul hi) ((Cv.post (m.turn_cv follows_n hx hy)
      (m.proj_cont m.north_ne)).congr_ev ?_)
    evt [hn]
    rw [m.rewind_eq hn, mul_assoc, m.relay_join hn, m.relay_self hn, mul_one]
  · refine tendsto_nhds_unique (hZ.mul hp) (hZ.congr_ev ?_)
    evt [hn]
    rw [rewind, mul_assoc, m.proj_sq hn]

private lemma outgoing_pair (hx : x ∈ m.sky) : m.Paired x (m.outgoing x) := by
  obtain ⟨Z, hZ, h⟩ := m.paired_cv hx cv_const
  rwa [outgoing, h.limUnder_eq]

private lemma outgoing_cv (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.rewind Cur.n y') (m.outgoing x) := by
  obtain ⟨Z, hZ, h⟩ := m.paired_cv hx hy
  have hO := m.outgoing_pair hx
  have he : m.outgoing x = Z := by
    rw [← hO.proj, ← hZ.right, ← mul_assoc, hO.left,
      ← hZ.left, mul_assoc, hZ.right, hZ.proj]
  rwa [he]

/-! Transfer the convergence from `normU` to depth normalization,
using `stretch` to read the gain `surge`. -/

private def power (r : ℝ) := r ^ ((m.c.r:ℝ) - 1/2)

/-- Limiting incoming matrix normalized by depth. -/
def signal (x : X 3) : EndR :=
  (m.power (m.stretch x))⁻¹ • m.incoming x

/-- Inverse with slow projection built in. -/
def transmit (x : X 3) : EndR :=
  m.power (m.stretch x) • m.outgoing x

private lemma power_ne (hx : x ∈ m.sky) : m.power (m.stretch x) ≠ 0 :=
  (Real.rpow_pos_of_pos (m.stretch_pos hx) _).ne'

lemma signal_right (hx : x ∈ m.sky) : m.signal x * m.transmit x = m.P x := by
  rw [signal, transmit, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (m.power_ne hx)]
  exact (m.outgoing_pair hx).right

lemma signal_left (hx : x ∈ m.sky) : m.transmit x * m.signal x = m.P m.north := by
  rw [signal, transmit, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ (m.power_ne hx)]
  exact (m.outgoing_pair hx).left

lemma proj_transmit (hx : x ∈ m.sky) : m.P m.north * m.transmit x = m.transmit x := by
  rw [← m.signal_left hx, mul_assoc, m.signal_right hx, transmit, smul_mul_assoc,
    (m.outgoing_pair hx).proj]

lemma proj_signal (hx : x ∈ m.sky) : m.P x * m.signal x = m.signal x * m.P m.north := by
  rw [← m.signal_right hx, mul_assoc, m.signal_left hx]

private lemma surge_eq (n : ℕ) (hx : x ≠ 0) :
    m.surge 0 (m.past n) x =
      m.h n ^ m.d * m.power (m.h n * m.ratio 0 (m.past n) x) := by
  have hd : m.d + ((m.c.r:ℝ) - 1/2) = 1/m.κ := by
    change 1/2 + 1/m.κ - (m.c.r:ℝ) + _ = _
    ring
  rw [surge, sub_zero, power, Real.mul_rpow (m.hpos n).le (m.ratio_pos _ _ hx).le,
    ← mul_assoc, ← Real.rpow_add (m.hpos n), hd,
    h, ← Real.exp_mul,
    show m.κ * m.past n * (1/m.κ) = m.past n by
      have := m.kpos
      field_simp]

lemma signal_cv (hx : x ∈ m.sky) (hy : Cv y' x) :
    Cv (m.h Cur.n ^ m.d • m.U (m.past Cur.n) 0 (m.move 0 (m.past Cur.n) y')) (m.signal x) := by
  have hp : Cv (m.power (m.h Cur.n * m.ratio 0 (m.past Cur.n) y')) (m.power (m.stretch x)) :=
    (m.stretch_cv follows_n hx hy).val.rpow_const (.inl (m.stretch_pos hx).ne')
  refine Cv.congr_ev ((hp.inv₀ (m.power_ne hx)).smul (m.incoming_cv hx hy)) ?_
  evt [hy.ev (eventually_ne_nhds hx.1)] with hne
  have hs := m.surge_trans 0 (m.past Cur.n) 0 hne
  rw [m.surge_self _ hne] at hs
  have hpow : m.power (m.h Cur.n * m.ratio 0 (m.past Cur.n) y') ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (m.hpos _) (m.ratio_pos _ _ hne)) _).ne'
  rw [relay, m.zero_past, normU, inv_eq_of_mul_eq_one_right hs, m.surge_eq _ hne,
    ← m.U_ang _ _ (m.move _ _ _), m.move_ang _ _ hne, smul_smul,
    mul_comm (m.h Cur.n ^ m.d), inv_mul_cancel_left₀ hpow]

lemma signal_cont (hx : x ∈ m.sky) : ContinuousAt m.signal x :=
  continuousAt_of_cv (f := fun y => m.h Cur.n ^ m.d •
    m.U (m.past Cur.n) 0 (m.move 0 (m.past Cur.n) y))
    (fun _ => m.signal_cv hx) (by
      filter_upwards [m.sky_open.mem_nhds hx] with y hy
      exact m.signal_cv hy cv_const)

lemma transmit_cont (hx : x ∈ m.sky) : ContinuousAt m.transmit x :=
  ((m.stretch_reg hx).continuousAt.rpow_const (.inl (m.stretch_pos hx).ne')).smul
    (continuousAt_of_cv (f := m.rewind Cur.n)
      (fun _ => m.outgoing_cv hx) (by
        filter_upwards [m.sky_open.mem_nhds hx] with y hy
        exact m.outgoing_cv hy cv_const))

lemma signal_scale (x : X 3) (r : ℝ) :
    m.signal (Real.exp r • x) = m.signal x := by
  simp only [signal, stretch, m.aim_scale, incoming, relay, m.turn_smul _ _ _ (Real.exp_pos _)]

lemma transmit_scale (x : X 3) (r : ℝ) :
    m.transmit (Real.exp r • x) = m.transmit x := by
  have hp : m.P (Real.exp r • x) = m.P x := by
    rw [← m.proj_ang, ang_smul (Real.exp_pos _), m.proj_ang]
  simp only [transmit, stretch, m.aim_scale, outgoing, rewind, hp, relay,
    m.turn_smul _ _ _ (Real.exp_pos _)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
