module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindRise -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import Mathlib.Analysis.Calculus.TangentCone.Prod

-- internal

/-!
# Angular zoom labels versus the normally-hyperbolic labels (V F1)

Fixed station. At past echo times n*L, basin rays approach north.
If they have the same normally-hyperbolic label, then they approach
one another at a fast exponential rate. Angular zoom labels are
continuously differentiable, hence (using scaling back from the echo)
equal. This factors the angular zoom label through the NH label.
Both are submersions; hence they have identical kernels and also
the factorization is via a local diffeomorphism. Using the local
inverse at north and again the echo scaling gives the converse
implication on the entire basin.

Under soft convergence, apply past sampling of generators to get
the two-sided weighted bound at the horizon. See last section below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open Wedge Ray Cyl Set

variable {c : Source.Config}

/-- Zoom angular label on a horizon slice (direction input `θ`). -/
@[expose] public def horY (S : Station c) (r t : ℝ) (θ : X 3) : X 2 :=
  X.tail (S.zoom.label r t (horLift .inner (S.H .inner) t θ)).1

namespace Winds
open Extensions
variable {S : Station c} (h : S.Winds)
include h

local notation "liftY" => horLift Side.inner (S.H Side.inner)
local notation "hor" => label Side.inner (S.G Side.inner) (S.H Side.inner)
local notation "north" => S.mark.orbit

variable {t u : ℝ} {p q : Phase 3}
variable {θ θ' : X 3} {south : Orbit}

open scoped Accelerate

-- begin internal

open _root_.Filter Topology
open Real (exp)

local notation "wind" => horFlow Side.inner (S.G Side.inner) (S.H Side.inner)
local notation "Nang" => S.mark.orbit.ang

-- end internal

/-- The inner horizon is a normally hyperbolic attractor. -/
public theorem attractor : IsAttractor 0 .inner (S.G .inner) (S.H .inner) := /-impl-/ by
  have cy := h.opt.cycle h.many .inner
  have k := h.opt.rates.pos
  have a := c.α_pos
  refine ⟨cy.good, cy.horizon, ⟨_, cy.pos, cy.periodic, cy.horPeriodic⟩,
    h.opt.attracts _, _, ?_, h.opt.growth, (h.opt.gain h.many).mono ?_⟩
  · positivity
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ k.le
  unfold bunch
  norm_num
  linarith only [h.rates.α_small]

-- begin internal

lemma h2 : IsHorizon 2 .inner (S.G .inner) univ (S.H .inner) :=
  h.attractor.horizon.of_le (by decide)

lemma g2 : GoodSide 2 .inner (S.G .inner) :=
  h.attractor.good.of_le (by decide)

lemma north_lift (t : ℝ) :
    Nang t ∈ shell 3 ∧ dir (S.mark.z t) = liftY t (Nang t) := by
  obtain ⟨_, ns, _⟩ := h.opt.ns
  refine ⟨(ns.liftN t).1, ?_⟩
  rw [← (ns.liftN t).2]
  exact (dir_dil (Real.exp_pos _) _).symm

lemma north_basin (t : ℝ) : S.zoom.Basin t (liftY t (Nang t)) := by
  rw [← (h.north_lift t).2]
  exact (h.mark_basin t).dir

omit h in
lemma orbit_wind {o : Orbit} (ho : IsOrbit (S.G .inner) S.L o) (hn : o.On .inner (S.H .inner))
    (t u : ℝ) : wind t u (o.ang t) = o.ang u := by
  rw [horFlow, ← (hn t).2, ho.dflow]; rfl

lemma lift_len (t : ℝ) (hn : θ ≠ 0) : len (liftY t θ).1 < 1 :=
  (h.h2.len_lift (mem_univ t) hn).2.trans (by norm_num)

lemma lift_ne (t : ℝ) (hn : θ ≠ 0) : (liftY t θ).2 ≠ 0 := by
  rw [← freq_pos, h.h2.freq_lift (by decide) (mem_univ _) hn]
  exact one_pos

lemma lift_reg (t : ℝ) (hn : θ ≠ 0) : CAt 1 (liftY t) θ :=
  (h.h2.reg_lift (j := 1) (by decide) (mem_univ t) hn).comp
    (f := fun x => (t, x)) θ (contDiffAt_const.prodMk contDiffAt_id)

local notation "epoch" => (fun n : ℤ => (n : ℝ) * S.L)

lemma epoch_bot : Tendsto epoch atBot atBot :=
  Tendsto.atBot_mul_const h.opt.pos (tendsto_intCast_atBot_iff.mpr tendsto_id)

omit h in
lemma orbit_epoch {o : Orbit} (ho : IsOrbit (S.G .inner) S.L o) (n : ℤ) :
    o.ang (epoch n) = o.ang 0 := by
  have per : Function.Periodic o.ang S.L := by intro t; rw [Orbit.ang, ho.shift]; rfl
  simpa only [zero_add, zsmul_eq_mul] using per.zsmul n 0

lemma lift_epoch (n : ℤ) : liftY (epoch n) = liftY 0 := by
  have per : Function.Periodic liftY S.L := (h.opt.horPeriodic _).lift _
  simpa only [zero_add, zsmul_eq_mul] using per.zsmul n 0

lemma basin_from_echo (n : ℤ) (hf : Flows S.zoom.g 0 t (epoch n) p)
    (hb : S.zoom.Basin 0 (dflow S.zoom.g t (epoch n) p)) : S.zoom.Basin t p := by
  have h1 := (h.echo.zsmul n).basin hb
  rw [zero_add] at h1
  have h2 := h1.dil hf.freq_pos
  rw [dflow, dil_dir] at h2
  simpa only [hf.flow_symm] using h2.flow hf.symm

local notation "point" => horLift Side.inner (S.H Side.inner) 0 (S.mark.orbit.ang 0)
local notation "traj" => dflow (S.G Side.inner)

lemma basin_echo_iff (hf : ∀ u ≤ t, Flows S.zoom.g 0 t u p) :
    S.zoom.Basin t p ↔ Tendsto (fun n => traj t (epoch n) p) atBot (𝓝 point) := by
  constructor
  · intro hb
    obtain ⟨_, ns, _⟩ := h.opt.ns
    apply tendsto_const_nhds.congr_dist
    apply (((h.basin_iff hf).mp hb).comp h.epoch_bot).congr
    intro n
    dsimp only [Function.comp_apply]
    rw [(h.north_lift _).2, orbit_epoch ns.north, h.lift_epoch, dist_comm]; rfl
  · intro lim
    obtain ⟨n, hm, hb⟩ := ((h.epoch_bot.eventually (eventually_le_atBot t)).and
      ((tendsto_const_nhds.prodMk_nhds lim).eventually
        (h.decodes.nhds (h.north_basin 0)))).exists
    exact h.basin_from_echo n (hf _ hm) hb

lemma pole_limit (hs : NorthSouth (S.G .inner) S.L (S.H .inner) north south)
    (hm : θ ∈ shell 3) (hθ : θ ≠ south.ang 0) :
    Tendsto (fun n => wind 0 (epoch n) θ) atBot (𝓝 (Nang 0)) := by
  apply tendsto_const_nhds.congr_dist
  apply ((hs.emanate 0 θ hm hθ).comp h.epoch_bot).congr
  intro n
  dsimp only [Function.comp_apply]
  rw [orbit_epoch hs.north, dist_comm]

local notation "rep" => (fun n θ => liftY 0 (wind 0 (epoch n) θ))

lemma tracks_echo (hx : p.1 ∈ ball 1) (hp : p.2 ≠ 0)
    {b : ℝ} (hb : b ≤ S.mark.v.κ / 2) :
    Tendsto (fun n => exp (-b * epoch n) * dist (traj t (epoch n) p) (rep n (hor t p)))
      atBot (𝓝 0) := by
  have ap := c.α_pos
  have kp := h.opt.rates.pos
  obtain ⟨C, _, H⟩ := h.attractor.asymptote h.opt.growth (by positivity) (h.opt.gain h.many)
  let d := 0.9 * S.mark.v.κ - 5 * c.α * S.mark.v.κ
  have pos : 0 < d - b := by
    dsimp [d]
    linarith only [hb, kp, mul_le_mul_of_nonneg_right h.rates.α_small kp.le]
  have lim : Tendsto (fun n => C * exp ((d-b) * epoch n + (-d*t))) atBot (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ (-d*t) (h.epoch_bot.const_mul_atBot pos))).const_mul C

  apply squeeze_zero' (.of_forall fun n => by positivity) _ lim
  filter_upwards [h.epoch_bot.eventually (eventually_le_atBot t)] with n hn
  have est := H t (epoch n) p hx hp (by simp [Side.sign, hn])
  rw [h.lift_epoch, abs_of_nonpos (sub_nonpos.mpr hn)] at est
  refine (mul_le_mul_of_nonneg_left est (Real.exp_pos _).le).trans_eq ?_
  change exp (-b * epoch n) * (C * exp (-d * _)) = _
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

lemma lift_inj (hm : θ ∈ shell 3) (hn : θ' ∈ shell 3)
    (he : liftY t θ = liftY t θ') : θ = θ' := by
  have E := h.h2.ang_lift (mem_univ t) (ne_zero_of_mem_shell hm)
  rwa [ang_of_mem hm, he, h.h2.ang_lift (mem_univ t) (ne_zero_of_mem_shell hn), ang_of_mem hn,
    eq_comm] at E

-- end internal

/-- The zoom basin means non-south horizon label. -/
public theorem basin_poles (hs : NorthSouth (S.G .inner) S.L (S.H .inner) north south)
    (hp : p.2 ≠ 0) (hx : p.1 ∈ ball 1) :
    S.zoom.Basin t p ↔ hor t p ≠ south.ang 0 := /-impl-/ by
  have hf : ∀ u ≤ t, Flows S.zoom.g 0 t u p := fun _ hu =>
    (h.g2.segment le_rfl hp hx (by simpa [Side.sign] using hu)).flows
  rw [h.basin_echo_iff hf]
  have track : Tendsto (fun n => dist (traj t (epoch n) p) (rep n (hor t p))) atBot (𝓝 0) := by
    simpa using h.tracks_echo (t := t) hx hp (half_pos h.opt.rates.pos).le
  have nm := (hs.liftN 0).1
  constructor
  · intro ht he
    have lim := ht.congr_dist track
    apply hs.distinct 0
    apply h.lift_inj (t := 0) nm (hs.liftS 0).1
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => ?_)
    dsimp only
    rw [he, orbit_wind hs.south hs.liftS, orbit_epoch hs.south]
  · intro he
    have lim := h.pole_limit hs (h.attractor.label_mem t hx hp) he
    exact (((h.lift_reg 0 (ne_zero_of_mem_shell nm)).continuousAt.tendsto).comp lim).congr_dist
      (track.congr fun _ => dist_comm ..)

-- begin internal

lemma wind_eq_iff (t u : ℝ) (ht : θ ≠ 0) (ht' : θ' ≠ 0) :
    wind t u θ = wind t u θ' ↔ ang θ = ang θ' := by
  rw [← h.h2.flow_ang t u θ, ← h.h2.flow_ang t u θ']
  exact (h.h2.flow_bij h.g2 t u).injOn.eq_iff (ang_mem ht) (ang_mem ht')

-- end internal

public theorem basin_lift (hs : NorthSouth (S.G .inner) S.L (S.H .inner) north south)
    (ht : θ ≠ 0) :
    S.zoom.Basin t (liftY t θ) ↔ ang θ ≠ south.ang t := /-impl-/ by
  have m := (hs.liftS t).1
  rw [h.basin_poles hs (h.lift_ne t ht) (show len _ ≤ 1 from (h.lift_len t ht).le),
    h.attractor.label_lift _ ht, ← orbit_wind hs.south hs.liftS t 0,
    ne_eq, h.wind_eq_iff _ _ ht (ne_zero_of_mem_shell m), ang_of_mem m]

-- begin internal

/-! ## Equality of labels and equality of kernels -/

def y (S : Station c) (r t : ℝ) (p : Phase 3) : X 2 := X.tail (S.zoom.label r t p).1

omit h in
lemma y_dflow (r : ℝ) (hp : S.zoom.Basin t p) (hf : Flows S.zoom.g 0 t u p) :
    y S r u (traj t u p) = y S r t p := by
  change X.tail (S.zoom.label r u (dir (flow S.zoom.g 0 t u p))).1 = _
  rw [dir, (hp.flow hf).label_dil _ (inv_pos.mpr hf.freq_pos), hp.label_flow hf]; rfl

lemma y_scale (r : ℝ) (hp : S.zoom.Basin t p) (n : ℤ) (hf : Flows S.zoom.g 0 t (epoch n) p)
    (i : Fin 2) :
    y S r t p i = exp (-S.v.b i * epoch n) * y S r 0 (traj t (epoch n) p) i := by
  rw [← y_dflow r hp hf]
  let q := traj t (epoch n) p
  have b : S.zoom.Basin (epoch n) q := (hp.flow hf).dir
  have e := (h.echo.zsmul (-n)).label b (r + epoch n)
  dsimp only at e
  rw [Int.cast_neg, neg_mul, add_neg_cancel, add_neg_cancel_right] at e
  change y S r (epoch n) q i = _ * y S r 0 q i
  unfold y
  rw [b.label_change r (r + epoch n), ← e, dilPhase, tail_dil, adil_apply, depth_rpow]
  have d : αs S.zoom.b i * S.zoom.b.κ = S.v.b i := div_mul_cancel₀ _ h.opt.rates.pos.ne'
  rw [d, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg, neg_mul]

lemma y_reg (r : ℝ) (hp : S.zoom.Basin t p) : CAt 1 (y S r t) p :=
  (h.decodes.label_reg hp r).fst.xtail

/-- Equal horizon label implies equal zoom angular label, by comparing
along past echoes. Near north we can use Lipschitzness of the
zoom label; tracking is fast enough even with the scaling loss. -/
lemma y_same (r : ℝ) (hp : S.zoom.Basin t p) (hq : S.zoom.Basin u q)
    (hx : p.1 ∈ ball 1) (hx' : q.1 ∈ ball 1) (eq : hor t p = hor u q) :
    y S r t p = y S r u q := by
  obtain ⟨K, D, Dn, lip⟩ := (h.y_reg r (h.north_basin 0)).exists_lipschitzOnWith
  ext i
  rw [← dist_le_zero]
  have b : S.v.b i ≤ S.mark.v.κ / 2 := by
    have o := h.opt.mark.ordered
    fin_cases i
    · exact (o.lt.trans o.half).le
    · exact o.half.le
  have tp := h.tracks_echo (t := t) hx (freq_pos.mp hp.freq_pos) b
  have tq := h.tracks_echo (t := u) hx' (freq_pos.mp hq.freq_pos) b
  rw [eq] at tp
  have lim := (tp.add tq).const_mul (K : ℝ)
  rw [add_zero, mul_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [((h.basin_echo_iff hp.flows).mp hp).eventually Dn,
    ((h.basin_echo_iff hq.flows).mp hq).eventually Dn,
    h.epoch_bot.eventually (eventually_le_atBot t), h.epoch_bot.eventually (eventually_le_atBot u)]
    with n hn hn' nt nu
  rw [h.y_scale r hp n (hp.flows _ nt), h.y_scale r hq n (hq.flows _ nu),
    dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_add, mul_left_comm (K : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist _ _ i).trans ((lip.dist_le_mul _ hn _ hn').trans
    (mul_le_mul_of_nonneg_left (dist_triangle_right ..) K.2))

lemma lift_ball (t : ℝ) (hn : θ ≠ 0) : (liftY t θ).1 ∈ ball 1 := (h.lift_len t hn).le

/-- Factorization through horizon label, the factor map simply
evaluation of `y` on generators at time zero. -/
lemma y_factor (r : ℝ) (hp : S.zoom.Basin t p) (hx : p.1 ∈ ball 1) :
    S.zoom.Basin 0 (liftY 0 (hor t p)) ∧ y S r t p = S.horY r 0 (hor t p) := by
  have pne := freq_pos.mp hp.freq_pos
  have m := h.attractor.label_mem t hx pne
  have ne := ne_zero_of_mem_shell m
  obtain ⟨_, ns, _⟩ := h.opt.ns
  have b : S.zoom.Basin 0 (liftY 0 (hor t p)) := by
    rwa [h.basin_lift ns ne, ang_of_mem m, ← h.basin_poles ns pne hx]
  refine ⟨b, h.y_same r hp b hx (h.lift_ball _ ne) ?_⟩
  rw [h.attractor.label_lift _ ne, h.h2.flow_self (mem_univ _) ne, ang_of_mem m]

-- end internal

public theorem horY_reg (r : ℝ) (ht : θ ≠ 0) (hb : S.zoom.Basin t (liftY t θ)) :
    CAt 1 (S.horY r t) θ := /-impl-/ by
  exact (h.y_reg r hb).comp θ (h.lift_reg t ht)

-- begin internal

lemma dy_factor (r : ℝ) (hp : S.zoom.Basin t p) (hx : p.1 ∈ ball 1) :
    fderiv ℝ (y S r t) p =
      (fderiv ℝ (S.horY r 0) (hor t p)).comp (fderiv ℝ (hor t) p) := by
  have unique : UniqueDiffWithinAt ℝ (ball 1 ×ˢ univ) p :=
    (ball_uniqueDiffOn one_pos).prod uniqueDiffOn_univ _ ⟨hx, mem_univ _⟩
  apply unique.eq (((h.y_reg r hp).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt)
  obtain ⟨hb, val⟩ := h.y_factor r hp hx
  have pn := freq_pos.mp hp.freq_pos
  have ne := ne_zero_of_mem_shell (h.attractor.label_mem t hx pn)
  have d1 := ((h.horY_reg r ne hb).differentiableAt (by decide)).hasFDerivAt
  have d2 := ((h.attractor.label_fixed_reg t hx pn).differentiableAt (by decide)).hasFDerivAt
  refine (d1.comp p d2).hasFDerivWithinAt.congr_of_eventuallyEq ?_ val
  have cv : Tendsto (fun q => (t, q)) (𝓝[ball 1 ×ˢ univ] p) (𝓝 (t, p)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [cv.eventually (h.decodes.nhds hp), self_mem_nhdsWithin] with q b x
  exact (h.y_factor r b x.1).2

lemma dy_onto (r : ℝ) (hp : S.zoom.Basin t p) : Function.Surjective (fderiv ℝ (y S r t) p) := by
  intro x
  obtain ⟨w, hw⟩ := (h.decodes.label_bijective hp r).surjective (X.cons 0 x, 0)
  refine ⟨w, ?_⟩
  have d := ((h.decodes.label_reg hp r).differentiableAt (by decide)).hasFDerivAt
  unfold y
  rw [X.fderiv_tail d.fst.differentiableAt, d.fst.fderiv]
  change X.tail (fderiv ℝ (S.zoom.label r t) p w).1 = _
  rw [hw, X.tail_cons]

omit h in
lemma ker_compare (f : Phase 3 →ₗ[ℝ] X 3) (g : Phase 3 →ₗ[ℝ] X 2)
    (nf : ¬ Function.Surjective f) (sg : Function.Surjective g) (le : f.ker ≤ g.ker) :
    f.ker = g.ker := by
  apply Submodule.eq_of_le_of_finrank_le le
  rw [← LinearMap.range_eq_top] at nf sg
  have dim (n : ℕ) : Module.finrank ℝ (X n) = n := by simp [X]
  have r := Submodule.finrank_lt nf
  rw [dim] at r
  have a := f.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  rw [sg, finrank_top, dim] at b
  omega

-- end internal

/-- Kernel of the zoom angular coordinate agrees with the fast bundle. -/
public theorem y_kernel (r : ℝ) (hp : S.zoom.Basin t p) (hx : p.1 ∈ ball 1) (w : Phase 3) :
    fderiv ℝ (fun q => X.tail (S.zoom.label r t q).1) p w = 0 ↔
      w ∈ fast .inner (S.G .inner) (S.H .inner) t p := /-impl-/ by
  let f := fderiv ℝ (hor t) p
  let g := fderiv ℝ (y S r t) p
  change w ∈ g.toLinearMap.ker ↔ w ∈ f.toLinearMap.ker
  rw [ker_compare f.toLinearMap g.toLinearMap _ (h.dy_onto r hp)]
  · intro v hv
    change fderiv ℝ (hor t) p v = 0 at hv
    change fderiv ℝ (y S r t) p v = 0
    rw [h.dy_factor r hp hx, ContinuousLinearMap.comp_apply, hv, map_zero]
  · intro surj
    obtain ⟨v, hv⟩ := surj (hor t p)
    change fderiv ℝ (hor t) p v = _ at hv
    have pne := freq_pos.mp hp.freq_pos
    have d := h.attractor.label_tangent t hx pne v
    rw [hv, dot_of_mem_shell (h.attractor.label_mem t hx pne)] at d
    exact one_ne_zero d

/-- Along the sphere of generators the zoom angular coordinates are
local coordinates. Here extended radially, adding the norm. -/
public theorem horY_bijective (r : ℝ) (ht : θ ≠ 0) (hb : S.zoom.Basin t (liftY t θ)) :
    Function.Bijective (fderiv ℝ (fun y => X.cons (len y) (S.horY r t y)) θ) := /-impl-/ by
  let F := fun y => X.cons (len y) (S.horY r t y)
  suffices hin : Function.Injective (fderiv ℝ F θ).toLinearMap from
    ⟨hin, LinearMap.surjective_of_injective hin⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v dv
  change fderiv ℝ (fun y => X.cons (len y) (S.horY r t y)) θ v = 0 at dv
  rw [X.fderiv_cons (differentiableAt_len ht) ((h.horY_reg r ht hb).differentiableAt (by decide)),
    fderiv_len_ang ht] at dv
  have d := congrFun dv 0
  rw [X.cons_zero, Pi.zero_apply] at d
  have dy := congrArg X.tail dv
  rw [X.tail_cons, X.tail_zero] at dy
  change fderiv ℝ (y S r t ∘ liftY t) θ v = 0 at dy
  rw [fderiv_comp θ ((h.y_reg r hb).differentiableAt (by decide))
    ((h.lift_reg t ht).differentiableAt (by decide)), ContinuousLinearMap.comp_apply] at dy
  have hv := (h.y_kernel r hb (h.lift_ball t ht) _).mp dy
  rw [h.attractor.fast_lift t ht, fderiv_ang ht, tanPart_of_dot d] at hv
  exact (smul_eq_zero.mp hv).resolve_left (inv_ne_zero (len_ne_zero.mpr ht))

-- begin internal

lemma horY_scale (r : ℝ) (ht : θ ≠ 0) (hb : S.zoom.Basin t (liftY t θ))
    (n : ℤ) (i : Fin 2) :
    S.horY r t θ i = exp (-S.v.b i * epoch n) * S.horY r 0 (wind t (epoch n) θ) i := by
  have e := h.y_scale r hb n (h.h2.segment_lift h.g2 t _ ht).flows i
  rw [h.h2.dflow_lift h.g2 t _ ht, h.lift_epoch] at e
  exact e

lemma horY_inj0 (r : ℝ) (m : θ ∈ shell 3) (m' : θ' ∈ shell 3)
    (hb : S.zoom.Basin 0 (liftY 0 θ)) (hb' : S.zoom.Basin 0 (liftY 0 θ'))
    (eq : S.horY r 0 θ = S.horY r 0 θ') : θ = θ' := by
  have ne := ne_zero_of_mem_shell m
  have ne' := ne_zero_of_mem_shell m'
  obtain ⟨_, ns, _⟩ := h.opt.ns
  have lim := h.pole_limit ns m (by simpa only [ang_of_mem m] using (h.basin_lift ns ne).mp hb)
  have lim' := h.pole_limit ns m'
    (by simpa only [ang_of_mem m'] using (h.basin_lift ns ne').mp hb')
  have z := ne_zero_of_mem_shell (h.north_lift 0).1
  have b := h.north_basin 0
  have reg := (contDiffAt_len z).xcons (h.horY_reg r z b)
  obtain ⟨D, Dn, inj⟩ := (CAt.inverse_facts reg le_rfl (h.horY_bijective r z b).injective).2.2.1
  obtain ⟨n, a, a'⟩ := ((lim.eventually Dn).and (lim'.eventually Dn)).exists
  apply (h.h2.flow_bij h.g2 0 (epoch n)).injOn m m'
  apply inj a a'
  dsimp only
  rw [len_of_mem_shell (h.h2.flow_mem h.g2 0 _ ne),
    len_of_mem_shell (h.h2.flow_mem h.g2 0 _ ne')]
  apply congrArg (X.cons _)
  ext i
  apply mul_left_cancel₀ (Real.exp_ne_zero (-S.v.b i * epoch n))
  rw [← h.horY_scale r ne hb, ← h.horY_scale r ne' hb', eq]

-- end internal

/-- Among rays in the basin, agreement of the zoom angular coordinates
is equivalent to agreement of the horizon labels. -/
public theorem y_eq_iff (r : ℝ) (hp : S.zoom.Basin t p) (hq : S.zoom.Basin u q)
    (hx : p.1 ∈ ball 1) (hx' : q.1 ∈ ball 1) :
    X.tail (S.zoom.label r t p).1 = X.tail (S.zoom.label r u q).1 ↔
      hor t p = hor u q := /-impl-/ by
  refine ⟨fun eq => ?_, h.y_same r hp hq hx hx'⟩
  obtain ⟨b, e⟩ := h.y_factor r hp hx
  obtain ⟨b', e'⟩ := h.y_factor r hq hx'
  exact h.horY_inj0 r (h.attractor.label_mem t hx (freq_pos.mp hp.freq_pos))
    (h.attractor.label_mem u hx' (freq_pos.mp hq.freq_pos)) b b' (e.symm.trans (eq.trans e'))

public theorem horY_inj (r : ℝ)
    (ht : θ ≠ 0) (ht' : θ' ≠ 0)
    (hb : S.zoom.Basin t (liftY t θ))
    (hb' : S.zoom.Basin t (liftY t θ')) :
    S.horY r t θ = S.horY r t θ' ↔ ang θ = ang θ' := /-impl-/ by
  unfold horY
  rw [h.y_eq_iff r hb hb' (h.lift_ball _ ht) (h.lift_ball _ ht'),
    h.attractor.label_lift _ ht, h.attractor.label_lift _ ht', h.wind_eq_iff _ _ ht ht']

-- begin internal

lemma north_fst (r t : ℝ) : (S.zoom.label r t (liftY t (Nang t))).1 = 0 := by
  have e := h.axis_label (r := r) (t := t)
    (neg_neg_of_pos (mul_pos (depth_pos ..) (h.valid 0).pos)) (h.reads_mark r t)
  rw [h.charted.emit_read] at e
  have b := h.mark_basin t
  rw [← (h.north_lift t).2, dir, b.label_dil r (inv_pos.mpr b.freq_pos), e, h.reads_mark]
  rfl

-- end internal

public theorem horY_north (r t : ℝ) :
    S.horY r t ((north).ang t) = 0 := /-impl-/ by
  rw [horY, h.north_fst]
  rfl

public theorem y_zero_iff (r : ℝ) (hp : S.zoom.Basin t p) (hx : p.1 ∈ ball 1) :
    X.tail (S.zoom.label r t p).1 = 0 ↔ hor t p = (north).ang 0 := /-impl-/ by
  have ht := ne_zero_of_mem_shell (h.north_lift 0).1
  rw [← h.horY_north r 0, horY, h.y_eq_iff r hp (h.north_basin _) hx (h.lift_ball 0 ht),
    h.attractor.label_lift _ ht, h.h2.flow_self (mem_univ _) ht, ang_of_mem (h.north_lift 0).1]

-- begin internal

/-! ## The local horizon graph

Prove the needed weighted position bound of V F1 by inverting the
current angular map as in F1.5; we need this only near north, only
at C¹, but with soft stability. In the soft limit, pick any time as
reference. Parameterize generators at this time by their angle;
sample in comoving coordinates back at a time infinitely far in the
past. By horizon persistence (via ray comparison with averaged
Hessian control) and zoom stability we have C¹ convergence, near
north, to evaluation of zoom labels on generators. Hence can solve
for infinitesimal comoving angles, obtaining infinitesimal comoving
vertical coordinate as well.
-/

section
variable {T : ℋ (Station c)} (hw : Ev T.Winds) (hs : ∀ δ > 0, Ev (soft δ S T))
include hw hs

lemma lift_cv {b : ℋ ℝ} {n : ℋ ℤ} (cb : Cv (b - epoch n) u)
    {η : ℋ (X 3)} (cη : Cv η θ) (ne : θ ≠ 0) :
    CvJet 1 (horLift .inner (T.H .inner) b) η (liftY u) θ := by
  have weak (m : ℋ ℤ) :
      WeakCmp (T.G .inner) Corr.id (epoch m) (S.G .inner) (horSet .inner (S.H .inner)) := by
    refine (weak_of_hessian .inner _ _ _ (h.opt.periodic _)
      (h.attractor.good.of_le (by decide))
      (hw.mono fun w => w.attractor.good.of_le (by decide)) h.opt.pos ?_ m).mono (subset_univ _)
    intro δ hδ
    evt [hs δ hδ] with e
    obtain ⟨w, hc, hw, hi, hh⟩ := e.symm.hess
    exact ⟨e.symm.metric _, w, hc, hw, hi, hh.hess _⟩
  have freezes : Freezes 0 .inner (T.G .inner) Corr.id := by
    refine ⟨hw.mono fun w => w.attractor.good, Ev.all (Corr.regular_id _), fun t => ?_⟩
    obtain ⟨m, v, cv⟩ := exists_cv_mod t h.opt.pos
    exact ⟨_, ⟨_, cv⟩, _, _, h.attractor, weak m⟩
  have reg : (15 : ℕ∞) ≤ 4 * c.M := by
    exact_mod_cast (show (15 : ℕ) ≤ 4 * c.M by have := h.many; omega)
  have trace := freezes.trace (hw.mono fun w => (w.opt.good.side _).of_le reg)
    (Ev.all (Corr.regular_id _))
    (hw.mono fun w => ⟨_, w.opt.pos, w.opt.periodic _, Corr.periodic_id _⟩)
    h.attractor (weak n)
  refine (trace.lift cb cη ne).right.congr ?_ .rfl
  evt [hw, cη.ev (compl_singleton_mem_nhds ne)] with w hη
  rw [← eq_theHorizon w.g2 w.attractor.horizon w.attractor.attracts]
  filter_upwards [compl_singleton_mem_nhds hη] with z hz
  rw [Corr.act_id, dir_of_freq (w.h2.freq_lift (by decide) (mem_univ b) hz)]

lemma current_angle {a b : ℋ ℝ} (past : Follows (a-b) atBot)
    {y : ℋ (X 2)} (cy : Cv y 0) :
    ∃ x : ℋ (X 3), Cv x 0 ∧ Ev (X.tail x = y ∧
      gap (T.H .inner) (T.zoom.chart (com focus T.zoom.b b (X.cons a x))) = 0) := by
  obtain ⟨n, u, cb⟩ := exists_cv_mod b h.opt.pos
  have pa : Follows (a - epoch n) atBot := by
    simpa using past.atBot_add cb
  have ne := ne_zero_of_mem_shell (h.north_lift u).1
  have basin := h.north_basin u
  -- Comoving position at a, as function of generator at b.
  let pos : ℋ (X 3 → X 3) := fun θ => (T.zoom.sample b b (horLift .inner (T.H .inner) b θ) a).1
  have jet (z : ℋ (X 3)) (cz : Cv z (Nang u)) :
      CvJet 1 pos z (fun θ => (S.zoom.label u u (liftY u θ)).1) (Nang u) := by
    have J := h.lift_cv hw hs cb cz ne
    exact (((h.follows hw hs n).tail
      (a := (b, b, horLift .inner (T.H .inner) b z)) (cb.prodMk_nhds (cb.prodMk_nhds J.val)) pa
      (h.lift_len u ne) basin).right.right.comp J).fst
  -- IFT: prescribe tail of this position (as well as length of parameter).
  have target : Cv (X.cons 1 y) (X.cons (len (Nang u)) (S.horY u u (Nang u))) := by
    rw [len_of_mem_shell (h.north_lift u).1, h.horY_north]
    exact cv_const.xcons cy
  obtain ⟨z, cz, hit⟩ := CvJet.exists_cv_preimage (fun z cz =>
    (CvJet.fixed (contDiffAt_len ne) cz).xcons (jet z cz).xtail)
    (h.horY_bijective u ne basin).surjective target
  refine ⟨pos z, ?_, ?_⟩
  · simpa only [h.north_fst] using (jet z cz).val
  evt [hw, cz.ev (eventually_ne_nhds ne), hit] with w nz eq
  refine ⟨by simpa only [X.tail_cons, Function.comp_apply] using congrArg X.tail eq, ?_⟩
  -- The sample indeed represents a point of the horizon.
  change gap _ (T.zoom.chart (com _ _ _ (event a (T.zoom.sample b b _ a)))) = _
  rw [← w.charted.event_emit, Zoom.sample, w.charted.emit_read]
  change gap _ (event a (dflow (T.G .inner) b a _)) = _
  rw [w.h2.dflow_lift w.g2 b a nz]
  exact w.h2.gap_lift (mem_univ _) (ne_zero_of_mem_shell (w.h2.flow_mem w.g2 b a nz))

/-- Express this result in aligned coordinates with given depth d. -/
lemma graph_small (a : ℋ ℝ) {d : ℋ ℝ} (tiny : Cv d 0) (dp : Ev (0 < d))
    {y : ℋ (X 2)} (cy : Cv (adil S.v d⁻¹ y) 0) :
    Ev (∃ v ∈ Ioo (-0.03) 0.03, |v| ≤ d ∧
      gap (T.H .inner) (T.orbit.phi (X.cons a (focus + X.cons v y))) = 0) := by
  let b : ℋ ℝ := a - Real.log d / S.v.κ
  have kp := h.opt.rates.pos
  have past : Follows (a-b) atBot := by
    simp only [b, sub_sub_cancel]
    have log := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨tiny, dp⟩)
    exact log.atBot_div_const kp
  obtain ⟨x, cx, gap⟩ := h.current_angle hw hs past cy
  have z : Cv (x 0) 0 := cx.post (continuous_apply 0).continuousAt
  evt [dp, tiny.ev (gt_mem_nhds (show (0:ℝ) < 0.03 by norm_num)),
    z.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)), gap, hs 1 one_pos]
    with dp dt small hit e
  have depth_eq : depth S.v b a = d := by
    simp only [b, depth, sub_sub_cancel, mul_div_cancel₀ _ kp.ne', Real.exp_log dp]
  have bound : |d * x 0| ≤ d := by
    rw [abs_mul, abs_of_pos dp]
    exact mul_le_of_le_one_right dp.le small.le
  refine ⟨_, abs_lt.mp (bound.trans_lt dt), bound, ?_⟩
  obtain ⟨eq, g⟩ := hit
  rw [show T.zoom.b = S.v from e.v.symm, com, X.cons_zero, X.tail_cons, depth_eq,
    ← X.cons_tail x, dil_cons, eq, adil_adil_inv dp] at g
  exact g

end

-- end internal

/-- The aligned horizon graph exists with weighted position bound,
uniformly in a soft neighborhood. -/
public theorem horizon_graph :
    ∃ ε > 0, ∃ C > 0, ∃ r > 0,
      ∀ T : Station c, T.Winds → soft ε S T →
      ∀ (t : ℝ) (θ : X 2), ‖θ‖ ≤ r →
      ∃ v ∈ Ioo (-0.03) 0.03, |v| ≤ C * rho S.v θ ∧
        gap (T.H .inner) (T.orbit.phi (X.cons t (focus + X.cons v θ))) = 0 := /-impl-/ by
  -- Transfer with ε infinitesimal, C=ε⁻¹, r=ε².
  apply Ev.const_iff.mp
  obtain ⟨ε, tiny, ep⟩ := exists_pos_cv_zero
  refine Ev.exists_and.mpr ⟨ε, ep, ?_⟩
  refine Ev.exists_and.mpr ⟨ε⁻¹, ep.mono fun hp => inv_pos.mpr hp, ?_⟩
  refine Ev.exists_and.mpr ⟨ε*ε, ep.mono fun hp => mul_pos hp hp, ?_⟩
  refine Ev.forall_imp.mpr fun T hw => Ev.imp_iff.mpr fun he =>
    Ev.forall_iff.mpr fun t => Ev.forall_imp.mpr fun x hx => ?_
  have hs : ∀ δ > 0, Ev (soft δ S T) := by
    intro δ hd
    evt [he, tiny.ev (gt_mem_nhds hd)] with e lt
    exact e.mono lt.le
  by_cases zero : Ev (x = 0)
  · evt [zero, hw] with hx w
    refine ⟨0, by norm_num, ?_⟩
    simpa [hx] using w.axis_gap t
  -- Choose depth d=C*ρ, still infinitesimal, with d⁻¹*ρ
  -- infinitesimal as required to solve.
  have w := h.rates.weights
  have pos := (Ev.not_iff.mpr zero).mono fun ne => w.rho_pos.mpr ne
  have dp : Ev (0 < ε⁻¹ * rho S.v x) := by
    evt [ep, pos] with h₁ h₂
    exact mul_pos (inv_pos.mpr h₁) h₂
  refine h.graph_small hw hs t ?_ dp ?_
  · refine squeeze_zero' (dp.mono fun hd => hd.le) ?_ tiny
    evt [ep, hx, (tiny.mul tiny).eventually (gt_mem_nhds (show (0:ℝ)*0 < 0.25 by norm_num))]
      with e small le
    exact (inv_mul_le_iff₀ e).mpr ((w.rho_le_norm (small.trans le.le)).trans small)
  · rw [cv_zero_iff, ← w.dom_rho dp]
    intro dom
    apply cv_zero_iff.mp tiny
    refine Gauge.Dom.mul_cancel_right ?_ (dp.mono fun hd => hd.ne')
    simp only [one_mul]
    refine dom.congr_right (ep.mono fun hp => ?_)
    rw [Real.norm_of_nonneg hp.le, mul_inv_cancel_left₀ hp.ne']

/-- Horizon tangent to aligned zero slice to weighted order one.
One-sided bounds also on each side. Uniform nearby in soft topology. -/
public theorem horizon_soft :
    ∃ ε > 0, ∃ C > 0, ∃ r > 0,
      ∀ T : Station c, T.Winds → soft ε S T →
      ∀ (t : ℝ) (x : X 3), ‖x‖ ≤ r →
        let g := gap (T.H .inner) (T.orbit.phi (X.cons t (focus+x)))
        (g ≤ 0 → x 0 ≤ C * rho S.v (X.tail x)) ∧
        (0 ≤ g → -C * rho S.v (X.tail x) ≤ x 0) := /-impl-/ by
  obtain ⟨ε, he, C, hc, r, hr, H⟩ := h.horizon_graph
  refine ⟨ε, he, C, hc, min r 0.02, by positivity, fun T w s t x hx => ?_⟩
  obtain ⟨hy, hv⟩ := le_min_iff.mp hx
  obtain ⟨v, mem, bd, eq⟩ := H T w s t _ ((X.norm_tail_le x).trans hy)
  have small : x 0 ∈ Ioo (-0.03) 0.03 :=
    abs_lt.mp ((norm_le_pi_norm x 0).trans_lt (hv.trans_lt (by norm_num)))
  have g := w.gap_strict t (X.tail x)
  have f := g.le_iff_le small mem
  have b := g.le_iff_le mem small
  rw [X.cons_tail, eq] at f b
  rw [abs_le, ← neg_mul] at bd
  exact ⟨fun l => (f.mp l).trans bd.2, fun l => bd.1.trans (b.mp l)⟩

end Winds

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
