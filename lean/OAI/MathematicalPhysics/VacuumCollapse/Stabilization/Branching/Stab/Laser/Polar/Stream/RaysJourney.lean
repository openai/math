module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.ReefEngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream

/-!
# A permitted journey from the vertex and its transport ODEs

On each side, write `(u, r)` for dome point (launch time, direction) and
unsigned radius, along the null ray shot from `u` on that side. `Trip`
denotes the domain, with vertex; `Step` its positive-radius portion.
We use the spoke geometry of `Cove.Core`, in particular radial convexity
and time ordering. `localPt` maps rays to the local diamond, with inverse
`boarding` off axis.

The smooth rate for amplitude transport is the one for `r • amp`, as
the box term of the naive potential has after parametrization the
leading `-1/r`. We relate ODEs to the transport operators.
We also prove a uniform smoothness estimate for such propagators.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Port Reef
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- One diamond size, one side. -/
structure Room where
  f : Cove
  side : Half
  d : ℝ

/-- Radius is the final argument or component (`(u, r)`). -/
abbrev VisitPt := SkyPt × ℝ

namespace Room

variable (R : Room)

structure Valid : Prop where
  g : R.f.Core
  top : R.d ≤ R.f.maxT

def resize (d' : ℝ) : Room := {R with d := d'}

abbrev cone := R.f.cone
abbrev chart := R.f.chart

def aim (q : VisitPt) := spoke R.side q.1 q.2

def trail (q : VisitPt) := R.cone.route (R.aim q)

def look (q : VisitPt) : SkyPt := ((R.trail q).t, (R.trail q).u)

def localPt (q : VisitPt) := (R.trail q).point

def position (q : VisitPt) := R.chart (R.localPt q)

def boarding (z : V 4) : VisitPt := (R.f.origin R.side z, rz z)

structure Trip (u : SkyPt) (r : ℝ) : Prop extends R.Valid where
  dome : Dome R.d u
  nonneg : 0 ≤ r
  spoke : R.aim (u, r) ∈ R.f.spokes
  polar : R.trail (u, r) ∈ Fleet.polar R.d

structure Step (u : SkyPt) (r : ℝ) : Prop extends R.Trip u r where
  pos : 0 < r

def trips : Set VisitPt := {q | R.Trip q.1 q.2}

variable {u : SkyPt} {r t : ℝ} {z : V 4} {l : Label}

/-! ## Trail basics -/

theorem aim_cd : ContDiff ℝ ∞ R.aim :=
  contDiff_fst.fst.prodMk ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst.snd)

theorem aim_normal (hu : Dome R.d u) :
    (R.aim (u, r)).normal = R.aim (u, r) :=
  Prod.ext rfl (Prod.ext rfl (dir_eq hu.2))

namespace Valid

variable {R} (h : R.Valid)
include h

theorem spoke_of (hu : Dome R.d u) (hr : |r| < 8 * R.f.L) :
    R.aim (u, r) ∈ R.f.spokes := by
  refine ⟨hu.1.trans_le h.top, ?_, rad_pos_iff.mp (hu.2.symm ▸ zero_lt_one)⟩
  change |R.side.sign * r| < _
  rwa [abs_mul, R.side.abs_sign, one_mul]

theorem spoke_zero (hu : Dome R.d u) : R.aim (u, 0) ∈ R.f.spokes :=
  h.spoke_of hu ((abs_zero.trans_lt (mul_pos (by norm_num) h.g.L_pos)))

theorem trail_zero (hu : Dome R.d u) : R.trail (u, 0) = (u.1, 0, u.2) := by
  have he : (R.aim (u, 0)).r = 0 := mul_zero _
  rw [trail, h.g.star.route_face (h.spoke_zero hu) he, R.aim_normal hu]
  exact Prod.ext rfl (Prod.ext he rfl)

theorem look_zero (hu : Dome R.d u) : R.look (u, 0) = u := by
  rw [look, h.trail_zero hu]

theorem localPt_zero (hu : Dome R.d u) : R.localPt (u, 0) = tx u.1 0 := by
  rw [localPt, h.trail_zero hu, Pnt.point]
  simp only [Pnt.t, Pnt.r, zero_smul]

theorem trip_zero (hu : Dome R.d u) : R.Trip u 0 := by
  refine ⟨h, hu, le_rfl, h.spoke_zero hu, ?_⟩
  rw [h.trail_zero hu]
  exact ⟨by simpa [Pnt.t, Pnt.r] using hu.1, (h.spoke_zero hu).2.2⟩

theorem half : R.d / 2 ≤ 8 * R.f.L := by
  have h : R.d ≤ 16 * R.f.L := h.top
  linarith only [h]

end Valid

private theorem signed_interval (hn : 0 ≤ r) (ht : t ∈ Icc 0 r) :
    R.side.sign * t ∈ uIcc 0 (R.side.sign * r) := by
  rcases R.side with _|_ <;> simp [Half.sign, hn, ht.1, ht.2, uIcc]

namespace Trip

variable {R} (h : R.Trip u r)
include h

theorem polar_max : R.trail (u, r) ∈ Fleet.polar R.f.maxT :=
  ⟨h.polar.1.trans_le h.top, h.polar.2⟩

theorem launch : R.cone.launch (R.trail (u, r)) = R.aim (u, r) :=
  (h.g.star.launch_route h.spoke h.polar_max).trans (R.aim_normal h.dome)

theorem trail_r : (R.trail (u, r)).r = R.side.sign * r :=
  h.g.star.route_r h.spoke

theorem abs_r : |(R.trail (u, r)).r| = r := by
  rw [h.trail_r, abs_mul, R.side.abs_sign, one_mul, abs_of_nonneg h.nonneg]

theorem normal : (R.trail (u, r)).normal = R.trail (u, r) :=
  Prod.ext rfl (Prod.ext rfl (dir_eq (h.g.star.route_u h.spoke)))

theorem dia : diamond R.d (R.localPt (u, r)) :=
  Pnt.point_dia h.polar

theorem dia_max : R.localPt (u, r) ∈ Ray.dia R.f.maxT :=
  Pnt.point_dia h.polar_max

theorem zone : R.position (u, r) ∈ R.f.diamond R.f.maxT :=
  ⟨_, h.dia_max, rfl⟩

theorem look_dome : Dome R.d (R.look (u, r)) :=
  ⟨dia_time h.dia, h.g.star.route_u h.spoke⟩

theorem rz_eq : rz (R.localPt (u, r)) = r := by
  rw [rz, localPt, Pnt.point, sp_tx, rad_smul, rad_dir h.polar.2, mul_one, h.abs_r]

theorem bound : r < R.d / 2 := by
  have hp := h.polar.1
  rw [h.abs_r] at hp
  linarith only [hp, abs_nonneg (R.trail (u, r)).t]

theorem trail_cd : ContDiffAt ℝ ∞ R.trail (u, r) :=
  (h.g.star.route_cd h.spoke).comp _ R.aim_cd.contDiffAt

theorem look_cd : ContDiffAt ℝ ∞ R.look (u, r) :=
  h.trail_cd.fst.prodMk h.trail_cd.snd.snd

theorem localPt_cd : ContDiffAt ℝ ∞ R.localPt (u, r) :=
  (Pnt.cd_point h.polar.2).comp _ h.trail_cd

theorem position_cd : ContDiffAt ℝ ∞ R.position (u, r) :=
  (h.g.chart_cd h.dia_max).comp _ h.localPt_cd

theorem grow {d' : ℝ} (hd' : d' ≤ R.f.maxT) (he : R.d ≤ d') :
    (R.resize d').Trip u r :=
  ⟨⟨h.g, hd'⟩, ⟨h.dome.1.trans_le he, h.dome.2⟩, h.nonneg, h.spoke, h.polar.1.trans_le he, h.polar.2⟩

theorem down (ht : t ∈ Icc 0 r) : R.Trip u t := by
  refine ⟨h.toValid, h.dome, ht.1, h.spoke_of h.dome (by
    rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (h.bound.trans_le h.half)), ?_⟩
  exact h.g.star.inward h.spoke h.polar (R.signed_interval h.nonneg ht)

theorem near : ∀ᶠ t in 𝓝 r, 0 ≤ t → R.Trip u t := by
  let score (p : Pnt) := |p.t| + 2 * |p.r|
  have hc : ContinuousAt (fun t => score (R.trail (u, t))) r :=
    (h.trail_cd.fst.continuousAt.abs.add (continuousAt_const.mul
      h.trail_cd.snd.fst.continuousAt.abs)).comp
        (show ContinuousAt (fun t => (u, t)) r from continuousAt_const.prodMk_nhds continuousAt_id)
  filter_upwards [hc.eventually (gt_mem_nhds h.polar.1), gt_mem_nhds (h.bound.trans_le h.half)]
    with t hp ht hn
  have hs := h.spoke_of h.dome (by rwa [abs_of_nonneg hn])
  exact ⟨h.toValid, h.dome, hn, hs, hp, rad_pos_iff.mp
    (zero_lt_one.trans_eq (h.g.star.route_u hs).symm)⟩

theorem farther : ∃ t, r < t ∧ R.Trip u t := by
  have hn : ∀ᶠ t in 𝓝[>] r, r < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hn.and
    (h.near.filter_mono (nhdsWithin_le_nhds (s := Ioi r)))).exists
  exact ⟨t, ht, ht' (h.nonneg.trans (le_of_lt ht))⟩

theorem down_step (ht : t ∈ Ioc 0 r) : R.Step u t :=
  ⟨h.down ⟨ht.1.le, ht.2⟩, ht.1⟩

end Trip

namespace Step

variable {R} (h : R.Step u r)
include h

theorem punct : Polar.punct R.d (R.localPt (u, r)) :=
  ⟨h.dia, h.rz_eq.symm ▸ h.pos⟩

theorem near_step : ∀ᶠ t in 𝓝 r, R.Step u t := by
  filter_upwards [h.near, lt_mem_nhds h.pos] with t hn hp using ⟨hn hp.le, hp⟩

theorem side : 0 < R.side.sign * (R.trail (u, r)).r := by
  rw [h.trail_r, R.side.sign_sign_mul]; exact h.pos

theorem signed_eq : signed R.side (R.localPt (u, r)) = R.trail (u, r) :=
  (signed_point h.polar.2 h.side).trans h.normal

theorem sight_eq : sight R.side (R.localPt (u, r)) = R.look (u, r) := by
  rw [look, ← h.signed_eq]; rfl

theorem origin_eq : R.f.origin R.side (R.localPt (u, r)) = u := by
  rw [Cove.origin, h.signed_eq, h.launch]; rfl

theorem left_inv : R.boarding (R.localPt (u, r)) = (u, r) :=
  Prod.ext h.origin_eq h.rz_eq

end Step

namespace Valid

variable {R} (h : R.Valid)
include h

theorem signed_max (hz : punct R.d z) : signed R.side z ∈ Fleet.polar R.f.maxT :=
  signed_mem _ (dia_mono h.top hz.1) (rad_pos_iff.mp hz.2)

theorem aim_boarding (hz : punct R.d z) :
    R.aim (R.boarding z) = R.cone.launch (signed R.side z) :=
  Prod.ext rfl (Prod.ext
    (h.g.star.launch_r (h.signed_max hz)).symm rfl)

theorem trail_boarding (hz : punct R.d z) :
    R.trail (R.boarding z) = signed R.side z := by
  rw [trail, h.aim_boarding hz, h.g.star.route_launch (h.signed_max hz)]
  exact Prod.ext rfl (Prod.ext rfl (dir_eq (Chart.sight_dome hz).2))

theorem right_inv (hz : punct R.d z) : R.localPt (R.boarding z) = z := by
  rw [localPt, h.trail_boarding hz, point_signed]

theorem boarding_step (hz : punct R.d z) : R.Step (R.boarding z).1 (R.boarding z).2 := by
  refine ⟨⟨h, h.g.origin_dome h.top hz, hz.2.le, ?_, ?_⟩, hz.2⟩
  · rw [Prod.eta, h.aim_boarding hz]
    exact h.g.star.launch_mem (h.signed_max hz)
  · rw [Prod.eta, h.trail_boarding hz]
    exact signed_mem _ hz.1 (rad_pos_iff.mp hz.2)

theorem exists_step (hz : punct R.d z) : ∃ u r, R.Step u r ∧ z = R.localPt (u, r) :=
  ⟨_, _, h.boarding_step hz, (h.right_inv hz).symm⟩

theorem boarding_cd (hz : punct R.d z) : ContDiffAt ℝ ∞ R.boarding z :=
  (h.g.origin_cd h.top hz).prodMk
    ((contDiffAt_rad (rad_pos_iff.mp hz.2)).comp z contDiff_sp.contDiffAt)

/-! ## Time ordering along the trip -/

theorem time_mono (hu : Dome R.d u) :
    StrictMonoOn (fun t => (R.cone.route (u.1, t, u.2)).t)
      (Ioo (-(8 * R.f.L)) (8 * R.f.L)) := by
  have hs {t} (ht : t ∈ Ioo (-(8 * R.f.L)) (8 * R.f.L)) :
      (u.1, t, u.2) ∈ R.f.spokes :=
    ⟨hu.1.trans_le h.top, abs_lt.mpr ht, (h.spoke_zero hu).2.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..) ?_ (fun _ ht =>
    (show (0 : ℝ) < 0.95 by norm_num).trans (h.g.star.route_speed (hs (interior_subset ht))).1)
  intro x hx
  exact ((h.g.star.route_cd (hs hx)).fst.comp (f := fun t => (u.1, t, u.2)) x
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    ).continuousAt.continuousWithinAt

end Valid

namespace Trip

variable {R} (h : R.Trip u r)
include h

theorem time_out (hs : R.side = .out) (ht : t ∈ Icc 0 r) :
    R.localPt (u, t) 0 ≤ R.localPt (u, r) 0 := by
  apply (h.time_mono h.dome).monotoneOn (abs_lt.mp (h.down ht).spoke.2.1)
    (abs_lt.mp h.spoke.2.1)
  change R.side.sign * t ≤ R.side.sign * r
  simpa [hs, Half.sign] using ht.2

theorem time_back (hs : R.side = .back) (ht : t ∈ Icc 0 r) :
    R.localPt (u, r) 0 ≤ R.localPt (u, t) 0 := by
  apply (h.time_mono h.dome).monotoneOn (abs_lt.mp h.spoke.2.1)
    (abs_lt.mp (h.down ht).spoke.2.1)
  change R.side.sign * r ≤ R.side.sign * t
  simpa [hs, Half.sign] using ht.2

theorem launch_out (hs : R.side = .out) : u.1 ≤ R.localPt (u, r) 0 := by
  simpa [h.localPt_zero h.dome] using h.time_out hs ⟨le_rfl, h.nonneg⟩

theorem launch_back (hs : R.side = .back) : R.localPt (u, r) 0 ≤ u.1 := by
  simpa [h.localPt_zero h.dome] using h.time_back hs ⟨le_rfl, h.nonneg⟩

end Trip

/-! ## Fundamental matrix -/

def delay (q : VisitPt) := R.f.lag R.side (R.trail q)
def rate (q : VisitPt) := R.f.regularRate R.side (R.trail q)
def liftM (q : VisitPt) := R.f.liftMatrix R.side q.1 q.2

theorem lift_eq (q : VisitPt) :
    R.liftM q = Micro.ampAlong (fun t => R.rate (q.1, t)) 0 q.2 := by
  rw [Micro.ampAlong]; rfl

theorem lift_zero (u : SkyPt) : R.liftM (u, 0) = 1 := by
  rw [R.lift_eq]
  exact Micro.ampAlong_self ..

namespace Trip

variable {R} (h : R.Trip u r)
include h

private theorem denom : 2 * R.f.psScale (R.position (u, r)) ≠ 0 :=
  mul_ne_zero (by norm_num) (h.g.psScale_pos h.zone).ne'

theorem delay_ne : R.delay (u, r) ≠ 0 :=
  div_ne_zero (mul_ne_zero R.side.sign_ne (h.g.star.factor_pos h.polar_max).ne') h.denom

theorem delay_cd : ContDiffAt ℝ ∞ R.delay (u, r) :=
  (contDiffAt_const.mul ((h.g.star.factor_cd h.polar_max).comp _ h.trail_cd)).div
    (contDiffAt_const.mul ((h.g.psScale_cd h.zone).comp _ h.position_cd)) h.denom

private theorem pot_cd : ContDiffAt ℝ ∞ (fun q =>
    (R.f.lc (R.position q)).phasePot (R.cone.k (R.trail q), 0)) (u, r) :=
  LC.phasePot_cd.contDiffAt.comp
    (f := fun q => (R.f.lc (R.position q), (R.cone.k (R.trail q), 0))) _
    (((h.g.lc_cd h.zone).comp _ h.position_cd).prodMk
      (((h.g.star.k_cd h.polar_max).comp _ h.trail_cd).prodMk contDiffAt_const))

theorem rate_cd : ContDiffAt ℝ ∞ R.rate (u, r) :=
  ((((contDiffAt_const (c := R.side.sign)).mul
    ((h.g.star.boxRem_cd h.polar_max).comp _ h.trail_cd)).div_const 2).smul
      (contDiffAt_const (c := (1 : MatAmp)))).add (h.delay_cd.smul h.pot_cd)

private theorem rate_cont : ContinuousOn (fun t => R.rate (u, t)) (Icc 0 r) := fun _ ht =>
  ((h.down ht).rate_cd.comp (f := fun t => (u, t)) _
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

theorem lift_cd : ContDiffAt ℝ ∞ R.liftM (u, r) := by
  rw [funext R.lift_eq]
  refine Micro.contDiffAt_ampAlong (by decide) (by decide) contDiffAt_const
    contDiffAt_id.snd (fun t ht => ?_)
  have ht' : t ∈ Icc 0 r := by rwa [← uIcc_of_le h.nonneg]
  exact (h.down ht').rate_cd.comp (f := fun q : VisitPt × ℝ => (q.1.1, q.2))
    ((u, r), t) (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)

theorem lift_det : (R.liftM (u, r)).det ≠ 0 := by
  rw [R.lift_eq]
  have e := Micro.ampAlong_cocycle isPreconnected_Icc h.rate_cont
    (left_mem_Icc.mpr h.nonneg) (right_mem_Icc.mpr h.nonneg) (left_mem_Icc.mpr h.nonneg)
  rw [Micro.ampAlong_self] at e
  exact Matrix.det_ne_zero_of_left_inverse e

end Trip

theorem Step.lift_deriv {R : Room} (h : R.Step u r) :
    HasDerivAt (fun t => R.liftM (u, t)) (R.rate (u, r) * R.liftM (u, r)) r := by
  obtain ⟨t, hrt, ht⟩ := h.farther
  simp only [R.lift_eq]
  exact (Micro.ampAlong_hasDerivWithinAt isPreconnected_Icc ht.rate_cont
    (left_mem_Icc.mpr ht.nonneg) ⟨h.nonneg, hrt.le⟩).hasDerivAt
      (Icc_mem_nhds h.pos hrt)

/-! ## Differentiating along the route -/

/-- Conversion of a local function to Eulerian. -/
def eu {E : Type} (v : V 4 → E) (x) := v (R.f.toChart x)

abbrev cov (q) := jCov (R.f.φ R.side) (R.position q)
abbrev coeff (q) := R.f.lc (R.position q)

/-- Transport at a local point on the punctured diamond, acting on a local
function. -/
def op (v : MeanFn) (z : V 4) : Ten ℝ :=
  let x := R.chart z
  (R.f.lc x).transport (jCov (R.f.φ R.side) x) (j1 (R.eu v) x)

namespace Step
open SmoothBranching.Micro.Extensions

variable {R} (h : R.Step u r)
include h

theorem cov_eq : (R.cov (u, r)).1 = R.cone.k (R.trail (u, r)) :=
  h.g.star.grad_φ h.polar_max h.side

theorem position_deriv :
    HasDerivAt (fun t => R.position (u, t))
      (R.delay (u, r) • (R.coeff (u, r)).vec (R.cov (u, r)).1) r := by
  have hd : HasDerivAt (fun t => R.side.sign * t) R.side.sign r := by
    simpa using (hasDerivAt_id' r).const_mul R.side.sign
  have he : R.delay (u, r) * (2 * R.f.psScale (R.position (u, r))) =
      R.side.sign * R.cone.factor (R.trail (u, r)) :=
    div_mul_cancel₀ _ h.denom
  rw [h.cov_eq, coeff, h.g.vec_eq h.zone, smul_smul, he, mul_smul]
  exact HasDerivAt.scomp r (h.g.star.route_deriv h.spoke h.polar_max) hd

section

variable {E : Type}

theorem back : R.f.toChart (R.position (u, r)) = R.localPt (u, r) :=
  h.g.left_inv h.dia_max

theorem eu_eq (v : V 4 → E) :
    R.eu v (R.position (u, r)) = v (R.localPt (u, r)) := by
  rw [eu, h.back]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem along {v : V 4 → E} (hv : DifferentiableAt ℝ v (R.localPt (u, r))) :
    HasDerivAt (fun t => v (R.localPt (u, t)))
      (R.delay (u, r) • ∑ a,
        (R.coeff (u, r)).vec (R.cov (u, r)).1 a • pd a (R.eu v) (R.position (u, r))) r := by
  have hv' : DifferentiableAt ℝ (R.eu v) (R.position (u, r)) :=
    (show DifferentiableAt ℝ v _ by rwa [h.back]).comp _
      ((h.g.toChart_cd ⟨_, h.dia_max, rfl⟩).differentiableAt (by decide))
  have hd := hv'.hasFDerivAt.comp_hasDerivAt r h.position_deriv
  rw [map_smul, fderiv_apply_eq_sum_pd] at hd
  exact hd.congr_of_eventuallyEq (h.near_step.mono fun _ ht => (ht.eu_eq v).symm)

end

theorem phase_deriv {ψ : PhaseFn} (hψ : DifferentiableAt ℝ ψ (R.localPt (u, r))) :
    HasDerivAt (fun t => ψ (R.localPt (u, t)))
      (-R.delay (u, r) * R.f.phaseOp R.side ψ (R.localPt (u, r))) r := by
  rw [Cove.phaseOp, Cove.D, neg_mul_neg]
  exact h.along hψ

theorem phase_iff {ψ : PhaseFn} (hψ : DifferentiableAt ℝ ψ (R.localPt (u, r))) (c : ℝ) :
    R.f.phaseOp R.side ψ (R.localPt (u, r)) = c ↔
      HasDerivAt (fun t => ψ (R.localPt (u, t))) (-R.delay (u, r) * c) r := by
  have hd := h.phase_deriv hψ
  exact ⟨fun he => he ▸ hd, fun hd' => mul_left_cancel₀ (neg_ne_zero.mpr h.delay_ne)
    (hd.unique hd')⟩

private theorem box :
    1 + r * R.delay (u, r) * boxJet (R.coeff (u, r)).a (R.cov (u, r)).2 =
      r * (R.side.sign * R.cone.boxRem (R.trail (u, r)) / 2) := by
  let X := R.position (u, r)
  let F := R.cone.factor (R.trail (u, r))
  let B := R.cone.boxRem (R.trail (u, r))
  let c := R.f.psScale X
  let w := boxJet (R.f.g X)⁻¹ (R.cov (u, r)).2
  have he := h.g.star.box h.polar_max
  rw [← h.g.star.hess_φ h.polar_max h.side, h.trail_r,
    ← boxJetL_apply, map_smul, boxJetL_apply] at he
  rw [coeff, h.g.psym_eq h.zone, ← boxJetL_apply, map_smul,
    smul_apply, boxJetL_apply]
  change 1 + r * (R.side.sign * F / (2 * c)) * (c * w) = _
  have hc : c ≠ 0 := (h.g.psScale_pos h.zone).ne'
  change F * (R.side.sign * r * w) = -2 + R.side.sign * r * B at he
  change _ = r * (R.side.sign * B / 2)
  rw [mul_assoc, ← mul_assoc (_ / (2 * c)), div_mul_eq_mul_div, mul_div_mul_right _ _ hc]
  linear_combination he / 2

theorem pot :
    1 + r • R.delay (u, r) • (R.coeff (u, r)).phasePot (R.cov (u, r)) = r • R.rate (u, r) := by
  have he : (R.coeff (u, r)).phasePot (R.cov (u, r)) =
      boxJet (R.coeff (u, r)).a (R.cov (u, r)).2 • (1 : MatAmp) +
      (R.coeff (u, r)).phasePot (R.cone.k (R.trail (u, r)), 0) := by
    simp only [LC.phasePot, h.cov_eq, ← boxJetL_apply, map_zero, zero_smul, zero_add]
  rw [he, smul_smul, smul_add, ← add_assoc, smul_smul, rate,
    Cove.regularRate, smul_add, smul_smul, ← h.box, add_smul, one_smul, smul_smul]
  rfl

theorem amp_deriv {v : MeanFn} (hv : DifferentiableAt ℝ v (R.localPt (u, r))) :
    HasDerivAt (fun t => t • v (R.localPt (u, t)))
      (R.rate (u, r) *ᵥ (r • v (R.localPt (u, r))) +
       r • R.delay (u, r) • R.op v (R.localPt (u, r))) r := by
  rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← h.pot,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    add_assoc, ← smul_add, ← smul_add]
  have he :
      (R.coeff (u, r)).phasePot (R.cov (u, r)) *ᵥ v (R.localPt (u, r)) +
        R.op v (R.localPt (u, r)) =
          ∑ a, (R.coeff (u, r)).vec (R.cov (u, r)).1 a • pd a (R.eu v) (R.position (u, r)) := by
    rw [op, LC.transport_eq_vec]
    rw [← h.eu_eq v]
    exact add_sub_cancel ..
  rw [he, add_comm]
  simpa only [one_smul] using! (hasDerivAt_id' r).smul (h.along hv)

theorem amp_iff {v : MeanFn} (hv : DifferentiableAt ℝ v (R.localPt (u, r))) (c : Ten ℝ) :
    R.op v (R.localPt (u, r)) = c ↔
      HasDerivAt (fun t => t • v (R.localPt (u, t)))
        (R.rate (u, r) *ᵥ (r • v (R.localPt (u, r))) +
          r • R.delay (u, r) • c) r := by
  have hd := h.amp_deriv hv
  refine ⟨fun he => he ▸ hd, fun hd' => ?_⟩
  have he := add_left_cancel (hd.unique hd')
  exact smul_right_injective _ h.delay_ne (smul_right_injective _ h.pos.ne' he)

/-- Solve when `r • v = M b` along the ray. -/
theorem amp_from {v : MeanFn} (hv : DifferentiableAt ℝ v (R.localPt (u, r))) {c : Ten ℝ}
    (b : ℝ → Ten ℝ)
    (he : ∀ t, R.Step u t → t • v (R.localPt (u, t)) = R.liftM (u, t) *ᵥ b t)
    (hd : HasDerivAt b ((R.liftM (u, r))⁻¹ *ᵥ (r • R.delay (u, r) • c)) r) :
    R.op v (R.localPt (u, r)) = c := by
  rw [h.amp_iff hv, he r h]
  have hh := h.lift_deriv.cmat_vec hd
  rw [mv_inv h.lift_det, ← Matrix.mulVec_mulVec] at hh
  exact hh.congr_of_eventuallyEq (h.near_step.mono fun t => he t)

end Step

/-! ## An outer section of the room

Choose a smooth radius on each dome direction lying in a band between
two diamonds. We will use this to obtain incoming past-dark constraints. -/

def cap (d : ℝ) : Set SkyPt := {u | |u.1| ≤ d ∧ rad u.2 = 1}

theorem isClosed_cap (d : ℝ) : IsClosed (cap d) :=
  (isClosed_le continuous_fst.abs continuous_const).inter
    (isClosed_eq (continuous_rad.comp continuous_snd) continuous_const)

theorem isCompact_cap (d : ℝ) : IsCompact (cap d) :=
  (isCompact_Icc (a := -d) (b := d) |>.prod (isCompact_rad_le 1)).of_isClosed_subset
    (isClosed_cap d) (fun _ h => ⟨abs_le.mp h.1, h.2.le⟩)

def score (q : VisitPt) := |(R.trail q).t| + 2 * |(R.trail q).r|

theorem Trip.score_le {R : Room} (h : R.Trip u r) (ht : t ∈ Icc 0 r) :
    R.score (u, t) ≤ R.score (u, r) := by
  refine le_of_forall_gt_imp_ge_of_dense (fun d hd => ?_)
  have he := h.g.star.inward h.spoke ⟨hd, h.polar.2⟩ (r := R.side.sign * t)
  exact (he (R.signed_interval h.nonneg ht)).1.le

namespace Valid

variable {R} (g : R.Valid)
include g

private theorem score_cont (hs : R.aim (u, r) ∈ R.f.spokes) :
    ContinuousAt R.score (u, r) :=
  let h := ((g.g.star.route_cd hs).comp _ R.aim_cd.contDiffAt).continuousAt
  h.fst.abs.add (continuousAt_const.mul h.snd.fst.abs)

theorem mkStep (half : R.d / 2 < 8 * R.f.L) (hu : Dome R.d u) (hr : r ∈ Ioc 0 (R.d / 2))
    (hs : R.score (u, r) < R.d) : R.Step u r := by
  have hp := g.spoke_of hu (show |r| < 8 * R.f.L by
    rw [abs_of_pos hr.1]; exact hr.2.trans_lt half)
  exact ⟨⟨g, hu, hr.1.le, hp, hs, rad_pos_iff.mp
    (zero_lt_one.trans_eq (g.g.star.route_u hp).symm)⟩, hr.1⟩

section

variable {d : ℝ} (hd : d < R.d)

include hd

open scoped Manifold in
theorem section_radius (hd' : R.f.Range R.d) :
    ∃ b : SkyPt → ℝ, ContDiff ℝ ∞ b ∧
      ∀ u ∈ cap d, R.Step u (b u) ∧ d < R.score (u, b u) := by
  have half : R.d / 2 < 8 * R.f.L := by
    linarith only [show R.d < 16 * R.f.L from hd'.top]
  let band (u : SkyPt) : Set ℝ := {r | u ∈ cap d → R.Step u r ∧ d < R.score (u, r)}
  have hc (u) : Convex ℝ (band u) := by
    refine (show (band u).OrdConnected from ⟨?_⟩).convex
    intro r hr t ht z hz hu
    obtain ⟨hr, hsr⟩ := hr hu
    have hs := (ht hu).1.down_step ⟨hr.pos.trans_le hz.1, hz.2⟩
    exact ⟨hs, hsr.trans_le (hs.score_le ⟨hr.nonneg, hz.1⟩)⟩
  have hloc (u) : ∃ r, ∀ᶠ u' in 𝓝 u, r ∈ band u' := by
    by_cases hu : u ∈ cap d
    swap
    · refine ⟨0, ?_⟩
      filter_upwards [(isClosed_cap d).isOpen_compl.mem_nhds hu] with u' hu' h using (hu' h).elim
    have hud : Dome R.d u := ⟨hu.1.trans_lt hd, hu.2⟩
    obtain ⟨s, hs, hs'⟩ := exists_between hd
    have hnn : 0 ≤ R.d / 2 := (half_pos hd'.pos).le
    have hp {r} (hr : r ∈ Icc 0 (R.d / 2)) := g.spoke_of hud (show |r| < 8 * R.f.L by
      rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt half)
    have hco : ContinuousOn (fun r => R.score (u, r)) (Icc 0 (R.d / 2)) :=
      fun _ hr => ((g.score_cont (hp hr)).comp (f := fun r => (u, r))
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    have h0 : R.score (u, 0) < s := by
      rw [score, g.trail_zero hud]
      simpa [Pnt.t, Pnt.r] using hu.1.trans_lt hs
    have h1 : s ≤ R.score (u, R.d / 2) := by
      have he : (R.trail (u, R.d / 2)).r = R.side.sign * (R.d / 2) :=
        g.g.star.route_r (hp ⟨hnn, le_rfl⟩)
      rw [score, he, abs_mul, R.side.abs_sign, abs_of_nonneg hnn, one_mul, mul_comm, div_mul_cancel₀ _
        (by norm_num)]
      exact hs'.le.trans (le_add_of_nonneg_left (abs_nonneg _))
    obtain ⟨r, hr, he⟩ := intermediate_value_Ioc hnn hco ⟨h0, h1⟩
    refine ⟨r, ?_⟩
    have hh := (g.score_cont (hp ⟨hr.1.le, hr.2⟩)).comp (f := fun v => (v, r))
      (continuousAt_id.prodMk_nhds continuousAt_const)
    filter_upwards [hh.eventually (Ioo_mem_nhds (hs.trans_eq he.symm) (he.trans_lt hs'))]
      with v hv h
    exact ⟨g.mkStep half ⟨h.1.trans_lt hd, h.2⟩ hr hv.2, hv.1⟩
  obtain ⟨b, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    𝓘(ℝ, SkyPt) hc hloc
  exact ⟨b, contMDiff_iff_contDiff.mp b.contMDiff, hb⟩

end

end Valid

/-! ## Consequences in a local past -/

theorem stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsPreconnected I)
    (hf : ∀ x ∈ I, HasDerivAt f 0 x) (hr : r ∈ I) (ht : t ∈ I) :
    f r = f t := by
  refine unique_linear_ode (γ := f) (δ := fun _ => f t) (b := fun _ => 0)
    (A := fun _ => 0) hI continuousOn_const ?_ ?_ ht rfl hr
  · simpa using fun x hx => (hf x hx).hasDerivWithinAt (s := I)
  · intro x hx
    rw [zero_apply, zero_add]
    exact hasDerivWithinAt_const ..

def darkAmp (P : ℝ → Prop) (v : MeanFn) : Prop :=
  ∀ z, punct R.d z → P (z 0) → v z = 0

section

variable {P : ℝ → Prop}

private def pastSteps (P : ℝ → Prop) (u : SkyPt) : Set ℝ :=
  {r | R.Step u r ∧ P (R.localPt (u, r) 0)}

private theorem past_conn (hp : Past P) : IsPreconnected (R.pastSteps P u) := by
  refine (show (R.pastSteps P u).OrdConnected from ⟨?_⟩).isPreconnected
  rintro r ⟨hr, hpr⟩ t ⟨ht, hpt⟩ z hz
  have hs := ht.down_step ⟨hr.pos.trans_le hz.1, hz.2⟩
  refine ⟨hs, ?_⟩
  cases h : R.side with
  | out => exact hp _ _ (ht.time_out h ⟨hs.nonneg, hz.2⟩) hpt
  | back => exact hp _ _ (hs.time_back h ⟨hr.nonneg, hz.1⟩) hpr

theorem back_dark {v : MeanFn} (G : R.Valid)
    (hv : ∀ z, punct R.d z → DifferentiableAt ℝ v z)
    (hp : Past P) (hf : R.darkAmp P (R.op v))
    (he : ∀ u r, R.Step u r → v (R.localPt (u, r)) ≠ 0 →
      ∃ t, R.Step u t ∧ P (R.localPt (u, t) 0) ∧ v (R.localPt (u, t)) = 0) :
    R.darkAmp P v := by
  intro z hz hpz
  by_contra hn
  obtain ⟨u, r, hr, rfl⟩ := G.exists_step hz
  obtain ⟨t, h, hp', he'⟩ := he u r hr hn
  have ht : t ∈ R.pastSteps P u := ⟨h, hp'⟩
  have ho := Micro.ampAlong_mulVec (g := fun t => t • v (R.localPt (u, t)))
    (b := fun t => R.rate (u, t)) (R.past_conn hp)
    (fun t ht => ((ht.1.rate_cd.comp (f := fun t => (u, t)) _
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt))
    (fun t ht => by
      have hd := ht.1.amp_deriv (hv _ ht.1.punct)
      rw [hf _ ht.1.punct ht.2, smul_zero, smul_zero, add_zero] at hd
      exact hd.hasDerivWithinAt)
    ht (show r ∈ _ from ⟨hr, hpz⟩)
  rw [he', smul_zero, Matrix.mulVec_zero] at ho
  exact smul_ne_zero hr.pos.ne' hn ho.symm

structure Starts (ψ : PhaseFn) : Prop where
  diff : ∀ z, punct R.d z → DifferentiableAt ℝ ψ z
  zero (u : SkyPt) : Dome R.d u →
    Tendsto (fun t => ψ (R.localPt (u, t))) (𝓝[>] 0) (𝓝 0)

namespace Starts

variable {R} {ψ : PhaseFn} (hψ : R.Starts ψ) (hp : Past P)
  (hf : darkPhase R.d P (R.f.phaseOp R.side ψ))
include hψ hp hf

private theorem at_past (hr : r ∈ R.pastSteps P u) (ht : t ∈ R.pastSteps P u) :
    ψ (R.localPt (u, r)) = ψ (R.localPt (u, t)) := by
  refine stationary (f := fun x => ψ (R.localPt (u, x))) (R.past_conn hp) ?_ hr ht
  rintro x ⟨hx, hpx⟩
  have hd := hx.phase_deriv (hψ.diff _ hx.punct)
  rw [hf _ hx.punct hpx, mul_zero] at hd; exact hd

private theorem at_zero (hr : R.Step u r)
    (hpast : ∀ t ∈ Ioc 0 r, P (R.localPt (u, t) 0)) :
    ψ (R.localPt (u, r)) = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hψ.zero _ hr.dome) ?_
  filter_upwards [Ioc_mem_nhdsGT hr.pos] with t ht
  exact hψ.at_past hp hf ⟨hr, hpast _ ⟨hr.pos, le_rfl⟩⟩ ⟨hr.down_step ht, hpast t ht⟩

theorem out_dark (G : R.Valid) (hs : R.side = .out) : darkPhase R.d P ψ := by
  intro z hz h
  obtain ⟨u, r, hr, rfl⟩ := G.exists_step hz
  exact hψ.at_zero hp hf hr (fun _ ht =>
    hp _ _ (hr.time_out hs ⟨ht.1.le, ht.2⟩) h)

theorem back_pocket (G : R.Valid) (hs : R.side = .back) {d : ℝ}
    (hlt : d < R.d) {b : SkyPt → ℝ}
    (hb : ∀ u ∈ cap d, R.Step u (b u) ∧ d < R.score (u, b u)) :
    let y := fun u => -ψ (R.localPt (u, b u))
    (∀ u, Dome d u → P u.1 → y u = 0) ∧
    darkPhase d P (fun z => ψ z + y (R.f.origin R.side z)) := by
  intro y
  have g : (R.resize d).Valid := ⟨G.g, hlt.le.trans G.top⟩
  have hard : darkPhase d P (fun z => ψ z + y (R.f.origin R.side z)) := by
    intro z hz hpz
    obtain ⟨u, r, h', rfl⟩ := g.exists_step hz
    have hr : R.Step u r := ⟨h'.grow G.top hlt.le, h'.pos⟩
    obtain ⟨hsu, hscore⟩ := hb u ⟨h'.dome.1.le, h'.dome.2⟩
    have hr' : r ≤ b u := by
      by_contra! he
      have hsmall : R.score (u, r) < d := h'.polar.1
      exact (hsmall.trans hscore).not_ge (hr.score_le ⟨hsu.nonneg, he.le⟩)
    change ψ _ + y (Cove.origin _ _ (R.localPt _)) = 0
    rw [hr.origin_eq]
    exact add_neg_eq_zero.mpr (hψ.at_past hp hf ⟨hr, hpz⟩
      ⟨hsu, hp _ _ (hsu.time_back hs ⟨hr.nonneg, hr'⟩) hpz⟩)
  refine ⟨?_, hard⟩
  intro u hu hpu
  have hs' := (hb u ⟨hu.1.le, hu.2⟩).1
  exact neg_eq_zero.mpr (hψ.at_zero hp hf hs'
    (fun _ ht => hp _ _ ((hs'.down_step ht).launch_back hs) hpu))

end Starts

end

end Room

/-! ## Uniform parameter jets for the fundamental matrix

We also need uniform bounds on arbitrary-order derivatives as the
geometry varies. We give a reusable estimate: with limited jets on
a closed time interval, so too for the propagator as a function of
parameters, including smooth variation of either endpoint. We argue
directly on jets by an integral estimate on short pieces.

Stated here for the matrix type used in our construction.
-/

namespace Corridor
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

open MeasureTheory
open scoped SmoothBranching.FastInstances.Normed

private theorem hop (n : ℕ) {C : ℝ} (hc : 0 ≤ C) (hn : 2 * C < n) (y : ℝ → ℝ)
    (hp : ∀ t, 0 ≤ y t) (b : BddAbove (y '' Icc 0 1))
    (h : ∀ a t M : ℝ, 0 ≤ a → a ≤ t → t ≤ 1 →
      (∀ u ∈ Icc a t, y u ≤ M) → y t ≤ y a + C * M * (t - a)) :
    y 1 ≤ 2 ^ n * y 0 := by
  have hpos : (0 : ℝ)<n := lt_of_le_of_lt (by positivity) hn
  let f (k : ℕ) := (k : ℝ) / n
  suffices p : ∀ k ≤ n, y (f k) ≤ 2 ^ k * y 0 by
    simpa only [f, div_self hpos.ne'] using p n le_rfl
  intro k
  induction k with
  | zero => simp [f]
  | succ k ih =>
    intro hk
    have ha : 0 ≤ f k := by unfold f; positivity
    have ht : f k ≤ f (k + 1) := by unfold f; gcongr; omega
    have hu : f (k + 1) ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hk)
    let M := sSup (y '' Icc (f k) (f (k + 1)))
    have cap {u} (hx : u ∈ Icc (f k) (f (k + 1))) : y u ≤ M :=
      le_csSup (b.mono (image_mono (Icc_subset_Icc ha hu))) (mem_image_of_mem y hx)
    have hM : 0 ≤ M := (hp _).trans (cap (left_mem_Icc.mpr ht))
    apply (cap (right_mem_Icc.mpr ht)).trans
    have hsmall : M ≤ y (f k) + M / 2 := by
      refine csSup_le ((nonempty_Icc.mpr ht).image y) ?_
      rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
      apply (h _ _ M ha h1 (h2.trans hu) (fun t e => cap ⟨e.1, e.2.trans h2⟩)).trans
      have p : 2 * C * (u - f k) ≤ 1 := calc
        _ ≤ n * (f (k + 1) - f k) := mul_le_mul hn.le (sub_le_sub_right h2 _)
          (sub_nonneg.mpr h1) hpos.le
        _ = 1 := by unfold f; push_cast; field_simp; ring
      linarith only [mul_le_mul_of_nonneg_left p hM]
    rw [pow_succ]
    linarith only [hsmall, ih (by omega)]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def I := Icc (0 : ℝ) 1

private def mm : MatAmp →L[ℝ] MatAmp →L[ℝ] MatAmp :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mul ℝ MatAmp))

private def Solves (A Y : X × ℝ → MatAmp) (x : X) : Prop :=
  ContinuousOn (fun t => A (x, t)) I ∧
  ∀ t ∈ I, HasDerivWithinAt (fun u => Y (x, u)) (A (x, t) * Y (x, t)) I t

private theorem estimate (k : ℕ) (A Y : X × ℝ → MatAmp) (x : X)
    (ha : ∀ t ∈ I, ContDiffAt ℝ k A (x, t))
    (hy : ∀ t ∈ I, ContDiffAt ℝ k Y (x, t))
    (ho : ∀ᶠ z in 𝓝 x, Solves A Y z)
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ t ∈ I, jnorm k A (x, t) ≤ D) {n : ℕ}
    (hn : 2 * (‖mm‖ * (2 ^ k * D)) < n) :
    jnorm k (fun z => Y (z, 1)) x ≤ 2 ^ n * jnorm k (fun z => Y (z, 0)) x := by
  let y (t : ℝ) (z : X) := Y (z, t)
  have c : ContinuousOn (fun t => jnorm k Y (x, t)) I := fun t ht =>
    ((hy t ht).continuousAt_jnorm.comp (continuousAt_const.prodMk_nhds continuousAt_id)
      ).continuousWithinAt
  apply hop n (by positivity) hn (fun t => jnorm k (y t) x) (fun _ => jnorm_nonneg ..)
  · obtain ⟨B, h⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
    exact ⟨B, by rintro _ ⟨t, q, rfl⟩; exact (jnorm_partial_left (hy _ q)).trans (h ⟨t, q, rfl⟩)⟩
  intro a t M h0 h h1 cap
  have i : Icc a t ⊆ I := Icc_subset_Icc h0 h1
  let f (z : X) u := A (z, u) * Y (z, u)
  have d : y t - y a =ᶠ[𝓝 x] (fun z => ∫ u in Icc a t, f z u) := by
    filter_upwards [ho] with z hz
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
    have yc : ContinuousOn (fun u => Y (z, u)) I := fun u hu => (hz.2 u hu).continuousWithinAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (yc.mono i)
      (fun u hu => (hz.2 u (i ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (h0.trans_lt hu.1) (hu.2.trans_le h1)))
      (((hz.1.mul yc).mono i).intervalIntegrable_of_Icc h)).symm
  have w : jnorm k (y t - y a) x ≤ ‖mm‖ * (2 ^ k * D) * M * (t - a) := by
    rw [jnorm_congr d, ← Real.volume_real_Icc_of_le h]
    apply jnorm_setIntegral_compact isCompact_Icc
    · intro u hu
      exact (mm.contDiff.comp_contDiffAt _ (ha _ (i hu))).clm_apply (hy _ (i hu))
    intro u hu
    refine (jnorm_bilinear mm
      ((ha _ (i hu)).comp x (contDiffAt_id.prodMk contDiffAt_const))
      ((hy _ (i hu)).comp x (contDiffAt_id.prodMk contDiffAt_const))).trans ?_
    rw [mul_assoc ‖mm‖ _ M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left ((jnorm_partial_left (ha _ (i hu))).trans (hb _ (i hu))) (by positivity))
      (cap _ hu) (jnorm_nonneg ..) (by positivity)) (by positivity)
  have cd (u) (hu : u ∈ Icc a t) : ContDiffAt ℝ k (y u) x :=
    (hy _ (i hu)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have v := cd a ⟨le_rfl, h⟩
  have j := jnorm_add (g := y t - y a) v ((cd t ⟨h, le_rfl⟩).sub v)
  rw [add_sub_cancel] at j
  exact j.trans (by gcongr)

private theorem endpoint (A Y : Hy (X × ℝ → MatAmp)) (x : Hy X)
    (ha : ∀ t : Hy ℝ, Ev (t ∈ I) → TameAt .base A (x, t))
    (hy : Ev (∀ t ∈ I, ContDiffAt ℝ ∞ Y (x, t)))
    (ho : Ev (∀ᶠ z in 𝓝 x, Solves A Y z))
    (hz : TameAt .base (fun z => Y (z, 0)) x) :
    TameAt .base (fun z => Y (z, 1)) x := by
  have c : Ev (∀ t ∈ I, ContDiffAt ℝ ∞ A (x, t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (ha _ ht).sm
  have e : Ev (ContDiffAt ℝ ∞ (fun z => Y (z, 1)) x) :=
    hy.mono fun h => (h _ ⟨zero_le_one, le_rfl⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨?_, fun _ => e⟩
  intro k
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))
  have ck : Ev (∀ t ∈ I, ContDiffAt ℝ k A (x, t)) :=
    c.mono fun h => fun t ht => (h _ ht).of_le hk
  have m : Ev (∃ t ∈ I, ∀ v ∈ I, jnorm k A (x, v) ≤ jnorm k A (x, t)) := by
    filter_upwards [ck] with i h
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) (fun t ht =>
      ((h t ht).continuousAt_jnorm.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt)
  obtain ⟨t, ht⟩ := ev_exists.mp m
  obtain ⟨D, hD, d⟩ := Budget.bound_base.mp ((ha t (ht.mono fun h => h.1)).jet k).bound
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (‖mm‖ * (2 ^ k * D)))
  have h : Ev (jnorm k (fun z => Y (z, 1)) x ≤ 2 ^ n * jnorm k (fun z => Y (z, 0)) x) := by
    filter_upwards [ck, ht, d, hy, ho] with i a m b y o
    refine estimate k A Y x a (fun t ht => (y t ht).of_le hk) o hD.le ?_ hn
    rw [abs_one, mul_one] at b
    exact fun t ht => (m.2 t ht).trans ((le_abs_self _).trans b)
  refine ⟨e.mono (fun h => h.of_le hk), ?_⟩
  have v : Ev (0 ≤ jnorm k (fun z => Y (z, 1)) x) := .of_forall (jnorm_nonneg ..)
  ugrow [v, h, (hz.jet k).bound]

private def jump (s e : X → ℝ) (x : X) (t : ℝ) :=
  t * (e x - s x) + s x

section
variable (R : X → ℝ → MatAmp) (s e : X → ℝ)

private def current (p : X × ℝ) :=
  (e p.1 - s p.1) • R p.1 (jump s e p.1 p.2)
private def run (p : X × ℝ) :=
  Micro.ampAlong (R p.1) (s p.1) (jump s e p.1 p.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem image_jump {x : X} : jump s e x '' I = uIcc (s x) (e x) := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem jumps {x : X} {t : ℝ} (ht : t ∈ I) : jump s e x t ∈ uIcc (s x) (e x) :=
  image_jump s e ▸ mem_image_of_mem _ ht

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem solves {x : X} (h : ContinuousOn (R x) (uIcc (s x) (e x))) :
    Solves (current R s e) (run R s e) x := by
  have d (t) : HasDerivWithinAt (jump s e x) (e x - s x) I t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (e x - s x)).add_const (s x))
  constructor
  · exact (continuousOn_const (c := e x - s x)).smul (h.comp (fun t _ => (d t).continuousWithinAt) (fun _ => jumps s e))
  · intro t ht
    rw [current, smul_mul_assoc]
    exact (Micro.ampAlong_hasDerivWithinAt isPreconnected_uIcc h left_mem_uIcc
      (jumps s e ht)).scomp t (d t) (fun _ => jumps s e)

private theorem near {x : X} (hs : ContinuousAt s x) (he : ContinuousAt e x)
    (h : ∀ t ∈ uIcc (s x) (e x), ContDiffAt ℝ ∞ (Function.uncurry R) (x, t)) :
    ∀ᶠ z in 𝓝 x, ContinuousOn (R z) (uIcc (s z) (e z)) := by
  have j (t : ℝ) : ContinuousAt (fun p : X × ℝ => (p.1, jump s e p.1 p.2)) (x, t) :=
    let a := hs.comp (continuousAt_fst (p := (x, t)))
    let b := he.comp (continuousAt_fst (p := (x, t)))
    continuousAt_fst.prodMk_nhds ((continuousAt_snd.mul (b.sub a)).add a)
  have p : ∀ᶠ z in 𝓝 x, ∀ t ∈ I, ContDiffAt ℝ 0 (Function.uncurry R) (z, jump s e z t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht =>
      (j t).eventually (((h _ (jumps s e ht)).of_le (by decide)).eventually (by decide)))
  filter_upwards [p] with z g v hv
  rw [← image_jump] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  exact ((g t ht).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

private theorem smooth [CompleteSpace X] {x : X} (hs : ContDiffAt ℝ ∞ s x) (he : ContDiffAt ℝ ∞ e x)
    (h : ∀ t ∈ uIcc (s x) (e x), ContDiffAt ℝ ∞ (Function.uncurry R) (x, t))
    (t) (ht : t ∈ I) : ContDiffAt ℝ ∞ (run R s e) (x, t) := by
  let a := hs.comp (x, t) contDiffAt_fst
  let d := he.comp (x, t) contDiffAt_fst
  refine Micro.contDiffAt_ampAlong (b := fun p : X×ℝ => R p.1) (t := fun p : X×ℝ => jump s e p.1 p.2)
    (by decide) (by decide) a ((contDiffAt_snd.mul (d.sub a)).add a)
    (fun v hv => ?_)
  exact (h v (uIcc_subset_uIcc left_mem_uIcc (jumps s e ht) hv)).comp ((x, t), v)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

end

variable [CompleteSpace X] {R : Hy (X → ℝ → MatAmp)} {s e : Hy (X → ℝ)} {x : Hy X}

private theorem tame (hx : TameAt .base id x) (hs : TameAt .base s x) (he : TameAt .base e x)
    (h : ∀ t : Hy ℝ, Ev (t ∈ uIcc (s x) (e x)) → TameAt .base (Function.uncurry R) (x, t)) :
    TameAt .base (fun z => Micro.ampAlong (R z) (s z) (e z)) x := by
  suffices w : TameAt .base (fun z => run R s e (z, 1)) x by
    simpa only [run, jump, one_mul, sub_add_cancel] using w
  have c : Ev (∀ t ∈ uIcc (s x) (e x), ContDiffAt ℝ ∞ (Function.uncurry R) (x, t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h _ ht).sm
  refine endpoint (current R s e) _ _ ?_ ?_ ?_ ?_
  · intro t ht
    have i : TameAt .base id (x, t) := by
      have z : TameAt .base id t := .of_compact isCompact_Icc (fun _ _ => contDiffAt_id) ht
      exact .id (((JAt.const (s := True) (x := (x, t)) hx.val).prodMk (.const z.val)).val)
    have a := i.fst.comp_left hs
    have d := (i.fst.comp_left he).sub a
    have p := i.snd.mul d
    simp only [mul_one] at p
    simpa only [mul_one] using! d.smul ((i.fst.prodMk (p.add a)).comp_left
      (h (jump s e x t) (ht.mono fun ht => jumps _ _ ht)))
  · filter_upwards [hs.sm, he.sm, c] with i a b r using smooth _ _ _ a b r
  · filter_upwards [hs.sm, he.sm, c] with i a b r
    exact (near _ _ _ a.continuousAt b.continuousAt r).mono fun _ => solves _ _ _
  · simp only [run, jump, zero_mul, zero_add, Micro.ampAlong_self]
    exact .const (.const _)

theorem propagate (hx : TameAt .base id x) (hs : TameAt .base s x) (he : TameAt .base e x)
    (h : ∀ t : Hy ℝ, Ev (t ∈ uIcc (s x) (e x)) → TameAt .base (Function.uncurry R) (x, t)) :
    TameAt .base (fun z => Micro.ampAlong (R z) (s z) (e z)) x ∧
    TameAt .base (fun z => (Micro.ampAlong (R z) (s z) (e z))⁻¹) x := by
  refine ⟨tame hx hs he h,
    (tame (R := R) hx he hs (fun t ht => h _ (by simpa only [uIcc_comm] using ht))).congr ?_⟩
  have c : Ev (∀ t ∈ uIcc (s x) (e x), ContDiffAt ℝ ∞ (Function.uncurry R) (x, t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h _ ht).sm
  filter_upwards [hs.sm, he.sm, c] with i a b r
  filter_upwards [near _ _ _ a.continuousAt b.continuousAt r] with z hz
  have coc := Micro.ampAlong_cocycle isPreconnected_uIcc hz left_mem_uIcc right_mem_uIcc left_mem_uIcc
  rw [Micro.ampAlong_self] at coc
  exact Matrix.inv_eq_left_inv coc

end Corridor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream
