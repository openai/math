module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.LimitingFrames
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SobolevFlow
import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationLaunch
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
import OAI.Analysis.Fourier.WeightedSobolev.Density
import OAI.Analysis.VectorCalculus.Solenoidal

/-!
# The returning profile

Paper V §§9.1–3 and basin interior argument (§9.5):
`storyTheory`, using `Locks.exists_frames` and `Locks.exists_ancient`
from [Extract](LimitingFrames.lean).
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Filter _root_.MeasureTheory Set Topology
open Real (exp sqrt log)

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-!
## Change of viscosity

Paper V §9.3; see also `k2:convert` in §9.5. We combine the change of viscosity
there with a parabolic scaling, so here it changes space, **not** time:

* given velocity `f` at viscosity V⁻²,
* the viscosity-one velocity is `x ↦ V • f (V⁻¹ • x)`.

This commutes with dilation and rotation; it sends a state to a state
without changing the scale clock. Here we do the bookkeeping for
velocities, launches in H, and their solutions.
-/

section

structure Conversion (ν V : ℝ) : Prop where
  pos : 0 < V
  vis : ν = (V^2)⁻¹

/-- Relation between a velocity field and its converted state. -/
structure Converted (V : ℝ) (f : R3 → R3) (g : E) : Prop where
  rep : GoodRep g
  eval (x : R3) : g.bcf (V • x) = V • f x

variable {ν V : ℝ}

namespace Converted

variable {f : R3 → R3} {g : E}

variable [SpaceTheory]

theorem rotated (h : Converted V f g) (Q : O3) :
    Converted V (fun x => Q (f (Q⁻¹ x))) (rotate Q g) where
  rep := h.rep.rotate Q
  eval x := by rw [bcf_rotate, map_smul, h.eval, map_smul]

theorem dilated (h : Converted V f g) (r : ℝ) :
    Converted V (fun x => r • f (r • x)) (dilate r g) where
  rep := h.rep.dilate r
  eval x := by rw [bcf_dilate, smul_comm, h.eval, smul_comm]

theorem translated (h : Converted V f g) (z : R3) :
    Converted V (fun x => f (z + x)) (translate (V • z) g) where
  rep := h.rep.translate _
  eval x := by rw [bcf_translate, ← smul_add, h.eval, add_comm]

theorem raw_ae (h : Converted V f g) (hv : 0 < V) :
    ((V^2)⁻¹ • dilate V g).val =ᵐ[volume] f := by
  refine (Lp.coeFn_smul ..).trans ?_
  filter_upwards [dilate_rep V h.rep.ae] with x hx
  rw [Pi.smul_apply, hx, h.eval, smul_smul V, ← sq, inv_smul_smul₀ (by positivity)]

theorem norm_sub {f' : R3 → R3} {g' : E}
    (h : Converted V f g) (h' : Converted V f' g') (hv : 0 < V) :
    MemLp (f - f') 4 volume ∧
    (eLpNorm (f - f') 4 volume).toReal = ((V^2)⁻¹ * V^(1/4 : ℝ)) * dist g g' := by
  let e := (V^2)⁻¹ • dilate V (g - g')
  have ae : e.val =ᵐ[volume] f - f' := by
    unfold e
    rw [map_sub, smul_sub]
    exact (Lp.coeFn_sub ..).trans ((h.raw_ae hv).sub (h'.raw_ae hv))
  refine ⟨(Lp.memLp _).ae_eq ae, ?_⟩
  rw [← eLpNorm_congr_ae ae, ← Lp.norm_def]
  change ‖(V^2)⁻¹ • dilate V (g - g')‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_dilate hv.le,
    ← dist_eq_norm, mul_assoc]

end Converted

theorem converted_decays_iff [SpaceTheory] {α : Type} [Preorder α] [ExponentialParameter α]
    {f f' : α → R3 → R3} {g g' : α → E} (hv : 0 < V)
    (h : ∀ᶠ i in atTop, Converted V (f i) (g i))
    (h' : ∀ᶠ i in atTop, Converted V (f' i) (g' i)) :
    DecaysFour (fun i => f i - f' i) ↔ Decays (fun i => dist (g i) (g' i)) := by
  have hk : 0 < (V^2)⁻¹ * V^(1/4 : ℝ) := by positivity
  constructor
  · intro hd
    apply (hd.2.const_mul (inv_pos.mpr hk).le).mono
    filter_upwards [h, h'] with i hi hi'
    rw [(hi.norm_sub hi' hv).2, inv_mul_cancel_left₀ hk.ne']
  · intro hd
    refine ⟨?_, (hd.const_mul hk.le).mono ?_⟩
    · filter_upwards [h, h'] with i hi hi' using (hi.norm_sub hi' hv).1
    · filter_upwards [h, h'] with i hi hi' using (hi.norm_sub hi' hv).2.le

/-- Time conversion followed by scaling. -/
def convertedLaunch (ν V : ℝ) (f : H) : E :=
  dilate V⁻¹ (ν⁻¹ • incl f)

namespace Conversion

variable (u : Conversion ν V)
include u

theorem viscosity_pos : 0 < ν := by have := u.pos; rw [u.vis]; positivity

theorem length : 0 < V⁻¹ := inv_pos.mpr u.pos

theorem factor : V⁻¹^2 = ν := by rw [inv_pow, ← u.vis]

theorem converted [SpaceTheory] {f : R3 → R3} {x : E} (hr : GoodRep x)
    (he : ∀ y, x.bcf y = ν⁻¹ • f y) : Converted V f (dilate V⁻¹ x) where
  rep := hr.dilate _
  eval y := by
    rw [bcf_dilate, inv_smul_smul₀ u.pos.ne', he, u.vis, inv_inv, sq,
      ← smul_smul, inv_smul_smul₀ u.pos.ne']

variable [FlowTheory]

theorem life_launch (f : H) : SobolevSolution.lifespan ν 1 f.val ≤ life (convertedLaunch ν V f) := by
  by_contra! lt
  obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real lt
  apply ht.asymm
  rw [convertedLaunch, FlowTheory.lt_life_dilate u.length, u.factor,
    ← lt_lifeH_iff u.viscosity_pos]
  exact ht'

theorem converted_S [SpaceTheory] {f : H} {t : ℝ} (ht : 0 ≤ t)
    (hl : t < SobolevSolution.lifespan ν 1 f.val) :
    Converted V (SobolevSolution.solution ν 1 f.val t) (S t (convertedLaunch ν V f)) := by
  rw [convertedLaunch, FlowTheory.S_dilate u.length, u.factor, S_incl_unit u.viscosity_pos ht hl,
    ← map_smul]
  apply u.converted (SpaceTheory.goodRep_incl _)
  intro y
  rw [SpaceTheory.bcf_incl, ← coe_SH u.viscosity_pos ht hl]
  exact HartleySpace.smul_apply (by decide) _ _ _

end Conversion

end

/-!
## Converting the ancient solution

Convert the ancient mild solution to viscosity one and view it in E.
-/

section

open FlowTheory AncientLimits

theorem time_conversion {ν : ℝ} (hν : 0 < ν) {h : ℝ → Profile} (hh : Solution ν h)
    : Solution 1 (fun t => ν⁻¹ • h (ν⁻¹ * t)) where
  div s hs := (hh.div _ (mul_neg_of_pos_of_neg (inv_pos.mpr hν) hs)).smul _
  step hst ht := by
    have hr := inv_pos.mpr hν
    obtain ⟨hl, eq⟩ := hh.step ((mul_lt_mul_iff_right₀ hr).mpr hst)
      (mul_neg_of_pos_of_neg hr ht)
    rw [← mul_sub] at hl eq
    obtain ⟨hl', eq'⟩ := StableCascade.Jump.scale_max hν hr hl
    rw [mul_inv_cancel₀ hν.ne'] at hl' eq'
    rw [map_smul, map_smul, eq]
    exact ⟨hl', eq' (right_mem_Icc.mpr (sub_nonneg.mpr hst.le))⟩

variable [FlowTheory]

theorem lift_ancient [SpaceTheory] {g : ℝ → Profile} (hg : Solution 1 g)
    (h : ∀ t < 0, MemLp (g t) 4 volume) :
    ∃ w, IsAncient w ∧ ∀ t < 0, (w t).bcf = g t := by
  choose! w hw using show ∀ t < 0, ∃ x : E, x.val =ᵐ[volume] g t from by
    intro t ht
    have e := (h t ht).coeFn_toLp
    exact ⟨⟨_, SpaceTheory.mem_Esub.mpr ((hg.div t ht).congr e.symm)⟩, e⟩
  have step {s t : ℝ} (hst : s ≤ t) (ht : t < 0) :
      ((t-s : ℝ) : EReal) < life (w s) ∧ S (t-s) (w s) = w t := by
    rcases hst.eq_or_lt with rfl|hs
    · simpa [S_zero] using life_pos (w s)
    have ae := (hw s (hs.trans ht)).trans (bcfToLp_ae ℝ _).symm
    obtain ⟨hl, eq⟩ := hg.step hs ht
    rw [← life_mild ae] at hl
    refine ⟨hl, E.ext ((bcf_ae (sub_pos.mpr hs) hl).trans ?_)⟩
    rw [bcf_mild ae (sub_pos.mpr hs) hl, BoundedMild.velocity, ← eq, contRep_bcfToLp]
    exact (hw t ht).symm
  refine ⟨w, ⟨fun t ht => ?_, @step⟩, fun t ht => E.bcf_eq (hw t ht)⟩
  obtain ⟨s, hs⟩ := exists_lt t
  have c : ContinuousAt (fun t => S (t-s) (w s)) t :=
    (continuousAt_S (step hs.le ht).1).comp (f := fun t => (t-s, w s)) (by fun_prop)
  apply ContinuousAt.continuousWithinAt
  apply c.congr
  filter_upwards [Ioo_mem_nhds hs ht] with r hr using (step hr.1.le hr.2).2

theorem Conversion.ancient [SpaceTheory] {ν V B c : ℝ} (u : Conversion ν V)
    {z : ℕ → Zoom ν B} {h : ℝ → Profile} (lim : AncientLimit c z h) :
    ∃ v, IsAncient v ∧ state v 0 ≠ 0 ∧
      ∀ s, Converted V (rawState h s) (state v s) := by
  have hν := u.viscosity_pos
  have h4 := (lim.lp_conv 4 (by norm_num)).limit
  obtain ⟨w, hw, eq⟩ := lift_ancient (time_conversion hν lim.solution)
    fun t ht => (h4 _ (mul_neg_of_pos_of_neg (inv_pos.mpr hν) ht)).const_smul _
  -- Follow time conversion with a scaling.
  let v t := dilate V⁻¹ (w (V⁻¹^2 * t))
  have cv {t} (ht : t < 0) : Converted V (h t) (v t) := by
    unfold v
    rw [u.factor]
    have ht' := mul_neg_of_pos_of_neg hν ht
    apply u.converted (hw.goodRep ht')
    rw [eq _ ht', inv_mul_cancel_left₀ hν.ne']
    intro; rfl
  refine ⟨v, hw.dilated u.length, ?_, fun s => (cv (scaleTime_neg s)).dilated _⟩
  rw [state_zero]
  intro e
  have ht : -(1/2:ℝ) < 0 := by norm_num
  apply lim.not_lp _ ht
  have ae := (cv ht).raw_ae u.pos
  rw [e, map_zero, smul_zero] at ae
  exact MemLp.zero.ae_eq ((Lp.coeFn_zero ..).symm.trans ae)

end

/-!
## The return

Paper V §9.3. We work in the viscosity-one variables. There is now
an ancient solution with a state y at scale time 0 approximated
by the epoch starts. The scale evolutions between successive
starts converge to a return `F D y = R · y`.
-/

section

variable {ν V n P : ℝ} {A : Set (Plume ν)} {p : Plume ν} {h : ℝ → AncientLimits.Profile} {y : E}

/-- The pose from the limit. -/
structure Frames.Image (d : Frames A n) (V : ℝ) (h : ℝ → AncientLimits.Profile) (y : E) : Prop where
  pose : IsReturning y
  returns : Returns y d.D d.R
  unit (s : ℝ) : Converted V (rawState h s) (F s y)

namespace Plume.Good

variable [SpaceTheory] (g : p.Good n P) (u : Conversion ν V)

def launch : H := ⟨p.f, SpaceTheory.mem_Hsub.mpr g.sol⟩

def Z1 (V : ℝ) (s : ℝ) : E :=
  zoom s (convertedLaunch ν V g.launch) p.T (V • p.z)

def w1 (V : ℝ) (i : ℕ) : E :=
  rotate (p.U i)⁻¹ (g.Z1 V (p.s i))

include g

omit [SpaceTheory] in
theorem start_time (i : ℕ) : 0 ≤ p.T - exp (-p.s i)^2/2 := by
  rw [g.clock, g.at_start]
  exact (g.time i).1

variable [FlowTheory]
include u

theorem converted_Z {s : ℝ} (ht : 0 ≤ p.T - exp (-s)^2/2) :
    Converted V (p.Z s) (g.Z1 V s) := by
  have hl : ((p.T - exp (-s)^2/2 : ℝ) : EReal) < SobolevSolution.lifespan ν 1 p.f := by
    rw [g.life, EReal.coe_lt_coe_iff]
    exact sub_lt_self _ (by positivity)
  exact ((u.converted_S (f := g.launch) ht hl).translated p.z).dilated _

theorem converted_w (i : ℕ) : Converted V (p.w i) (g.w1 V i) := by
  have c := (g.converted_Z u (g.start_time i)).rotated (p.U i)⁻¹
  rw [inv_inv] at c
  exact c

theorem starts1 (hs : DecaysFour fun i => p.w i - rawState h 0)
    (hy : Converted V (rawState h 0) y) :
    Decays fun i => dist (g.w1 V i) y :=
  (converted_decays_iff u.pos (Eventually.of_forall (g.converted_w u))
    (Eventually.of_forall (fun _ => hy))).mp hs

omit u

theorem Z1_advance (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rotate (p.U i)⁻¹ (g.Z1 V (p.s i + t)) = F t (g.w1 V i) := by
  unfold w1 Z1
  rw [zoom_add (g.start_time i) ht, F_rotate ht]

theorem returns (d : Frames A n) (hp : p ∈ A)
    (hs : Tendsto (g.w1 V) atTop (𝓝 y)) (hl : Regular d.D y) :
    Returns y d.D d.R := by
  have pos (i : ℕ) : 0 ≤ p.s (i+1) - p.s i :=
    sub_nonneg.mpr (g.s_strictMono (Nat.lt_succ_self i)).le
  have left := hl.tendsto_F (d.tendsto_increment hp) (Eventually.of_forall pos) hs
  have right := continuousAt_rotate.tendsto.comp ((d.rot p hp).limit.prodMk_nhds
    (hs.comp (tendsto_add_atTop_nat 1)))
  refine ⟨d.D_pos, tendsto_nhds_unique left (right.congr (fun i => ?_))⟩
  change rotate (p.R i) (g.w1 V (i+1)) = F _ _
  rw [← g.Z1_advance i (pos i), add_sub_cancel, R, ← rotate_rotate, w1,
    rotate_rotate_inv]

end Plume.Good

variable [SpaceTheory] [FlowTheory]

theorem Frames.exists_image (d : Frames A n) (u : Conversion ν V) {B c : ℝ}
    {z : ℕ → AncientLimits.Zoom ν B} (lim : AncientLimits.AncientLimit c z h)
    (hp : p ∈ A) (g : p.Good n P) (hs : DecaysFour fun i => p.w i - rawState h 0) :
    ∃ y, d.Image V h y := by
  obtain ⟨v, hv, ne, conv⟩ := u.ancient lim
  have hl : Regular d.D (state v 0) := by
    rw [state_zero]
    have h := hv.lives (by norm_num : -(1/2:ℝ) < 0)
    rw [neg_neg] at h
    exact all_regular_iff.mpr h _ d.D_pos.le
  have hr := g.returns d hp (g.starts1 u hs (conv 0)).limit hl
  have hp' := hv.returningProfile ne hr
  exact ⟨state v 0, ⟨v, hp', rfl⟩, hr, fun s => by rw [hv.F_state_zero]; exact conv s⟩

theorem Frames.Image.periodic {d : Frames A n} (m : d.Image V h y)
    (hv : 0 < V) (s : ℝ) (x : R3) :
    rawState h (s + d.D) x = d.R (rawState h s (d.R⁻¹ x)) := by
  apply smul_right_injective _ hv.ne'
  beta_reduce
  rw [← (m.unit _).eval, add_comm, m.pose.F_add, m.returns.2, m.pose.F_rotate,
    bcf_rotate, map_smul, (m.unit _).eval, map_smul]

end

/-!
## Tracking in L⁴

Paper V §9.3. Compare with the posed solution, first at starts,
then at all times by finite-time Lipschitz propagation.

For the phase and orientation errors we need a positive Hölder
exponent for small shifts and rotations of the fixed returning
state; in fact we can use the stronger Lipschitz estimate for
orbit maps in the pose theory.
-/

section

variable {ν V n P : ℝ} {A : Set (Plume ν)} {p : Plume ν} {d : Frames A n}
  {h : ℝ → AncientLimits.Profile} {y : E}

namespace Frames

/-- Fitted pose for a plume. -/
def fit (d : Frames A n) (p : Plume ν) (y : E) : E :=
  rotate (d.pose p) (F (-d.phase p) y)

/-- Transfer a discrete bound to scale time. -/
theorem fill (d : Frames A n) (hp : p ∈ A) {a : ℕ → ℝ} {b : ℝ → ℝ}
    (ha : Decays a)
    (hb : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (d.D+2), b (p.s i + t) ≤ a i) :
    Decays b := by
  let c := d.phase p + 1
  let j (s : ℝ) := ⌊(s-c)/d.D⌋₊
  have hj : Tendsto j atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_atTop_add_const_right _ (-c) tendsto_id).atTop_div_const d.D_pos)
  have low (s : ℝ) : s-c < (j s+1 : ℝ)*d.D :=
    (div_lt_iff₀ d.D_pos).mp (Nat.lt_floor_add_one _)
  have hd := d.D_pos
  have gap : ∀ᶠ s in atTop, (2*d.D)⁻¹ * s ≤ j s := by
    filter_upwards [eventually_ge_atTop (2*(c+d.D))] with s hs
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [low s]
  apply (ha.comp hj (by positivity) gap).mono
  have hr := (d.tendsto_residual hp).eventually (Icc_mem_nhds (neg_lt_zero.mpr one_pos) one_pos)
  filter_upwards [eventually_ge_atTop c, hj.eventually hr, hj.eventually hb] with s hs hr' hb'
  have high : (j s : ℝ)*d.D ≤ s-c :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hs) hd.le))
  have : s - p.s (j s) ∈ Icc 0 (d.D+2) := by
    constructor <;> linarith [hr'.1, hr'.2, low s]
  simpa using hb' _ this

namespace Image

variable [SpaceTheory] [FlowTheory] (m : d.Image V h y)
include m

omit [SpaceTheory] [FlowTheory] in
theorem fit_mem (p : Plume ν) : d.fit p y ∈ m.pose.profile.poses :=
  ⟨_, _, rfl⟩

theorem evolve_fit (p : Plume ν) (s : ℝ) :
    F s (d.fit p y) = rotate (d.pose p) (F (s-d.phase p) y) := by
  rw [fit, (m.pose.shift _).F_rotate, ← m.pose.F_add, add_comm, sub_eq_add_neg]

variable [PoseGeometry]

theorem fit_starts (hp : p ∈ A) :
    Decays fun i => dist (rotate (p.U i)⁻¹ (F (p.s i) (d.fit p y))) y := by
  obtain ⟨C, hC, lip⟩ := PoseGeometry.orbit_lip m.pose.profile
  apply (((d.rotations p hp).add (d.phases p hp)).const_mul hC.le).mono
  refine Eventually.of_forall fun i => ?_
  let t := p.s i - (d.phase p + i*d.D)
  have he : F (p.s i - d.phase p) y = rotate (d.R^i) (F t y) := by
    rw [show _ - d.phase p = t + i*d.D by dsimp [t]; ring]
    simpa using m.returns.periodicity m.pose (i:ℤ) t
  rw [m.evolve_fit, he, rotate_rotate (d.pose p), rotate_rotate]
  refine (lip y m.pose.mem_profile _ _).trans ?_
  rw [← dist_mul_left (p.U i), mul_inv_cancel_left, mul_one, dist_comm, Real.dist_eq]

variable (u : Conversion ν V) (hp : p ∈ A) (g : p.Good n P)
  (hs : DecaysFour fun i => p.w i - rawState h 0)
include hp hs u

/-- Tracking in viscosity-one variables. -/
theorem decay : Decays fun s => dist (g.Z1 V s) (F s (d.fit p y)) := by
  have hw := g.starts1 u hs (show Converted V (rawState h 0) y by simpa using m.unit 0)
  have hf := m.fit_starts hp
  have hy := m.pose.profile.returning (m.fit_mem p)
  obtain ⟨K, U, hU, lip⟩ :=
    (m.pose.regular (d.D+2) (by linarith [d.D_pos])).lipschitz_F
  refine d.fill hp ((hw.add hf).const_mul (show 0 ≤ (K:ℝ) by positivity)) ?_
  filter_upwards [hw.limit hU, hf.limit hU] with i hi hi'
  intro t ht
  rw [← dist_rotate (p.U i)⁻¹, g.Z1_advance i ht.1, hy.F_add, ← F_rotate ht.1]
  refine ((lip _ ht).2.dist_le_mul _ hi _ hi').trans ?_
  exact mul_le_mul_of_nonneg_left (dist_triangle_right ..) K.coe_nonneg

include g

theorem unit_tracks (f : H) (hf : f.val = p.f) :
    Tracks (ν⁻¹ • incl f) (ν * p.T, p.z, rotate (d.pose p) (F (-log V - d.phase p) y)) := by
  have tr : Tracks (convertedLaunch ν V g.launch) (p.T, V • p.z, d.fit p y) := by
    refine tracks_iff.mpr
      ⟨g.T_pos, g.life.ge.trans (u.life_launch g.launch),
        m.pose.profile.returning (m.fit_mem p), ?_⟩
    obtain ⟨a, ha, C, hC, h⟩ := m.decay u hp g hs
    exact ⟨C, hC, a, ha, h⟩
  -- Undo the extra dilation.
  have t : Tracks (ν⁻¹ • incl f)
      (undo 0 0 V⁻¹ (p.T, V • p.z, d.fit p y)) := by
    apply Tracks.of_restart le_rfl (by simpa using FlowTheory.life_pos _) u.length
    rw [restart, translate_zero, FlowTheory.S_zero, show f = g.launch from Subtype.ext hf]
    exact tr
  simpa only [undo, zero_add, u.factor, inv_smul_smul₀ u.pos.ne', Real.log_inv, m.evolve_fit]
    using t

theorem tracking : DecaysFour (trackingError p h (d.pose p) (d.phase p)) := by
  let f (s : ℝ) (x : R3) := d.pose p (rawState h (s-d.phase p) ((d.pose p)⁻¹ x))
  have hf (s : ℝ) : Converted V (f s) (F s (d.fit p y)) := by
    rw [m.evolve_fit]
    exact (m.unit _).rotated _
  refine (converted_decays_iff (f := p.Z) u.pos ?_ (Eventually.of_forall hf)).mpr
    (m.decay u hp g hs)
  filter_upwards [(tendsto_zoomTime p.T).eventually_const_le g.T_pos]
    with _ ht using g.converted_Z u ht

end Image

end Frames

end

/-!
## Uniform jet tracking

Last claim in Paper V §9.3. Use analytic smoothing on the last
scale-time step of length 1. To read the answer in the original
coordinates, factor in the dilation at the beginning of that
step, not the end.
-/

section

open FlowTheory
open scoped BoundedContinuousFunction

theorem compact_compare {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b : ℝ → X} {K : Set X} {f : X → Y} {P : X → Prop}
    (hk : IsCompact K) (hb : ∀ s, b s ∈ K)
    (hf : ∀ x ∈ K, ∃ C, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y)
    (hd : Decays fun s => dist (a s) (b s)) :
    (∀ᶠ s in atTop, P (a s)) ∧ Decays fun s => dist (f (a s)) (f (b s)) := by
  suffices ∃ C ≥ (0:ℝ), ∀ᶠ s in atTop,
      P (a s) ∧ dist (f (a s)) (f (b s)) ≤ C * dist (a s) (b s) by
    obtain ⟨C, hC, h⟩ := this
    exact ⟨h.mono fun _ => And.left, (hd.const_mul hC).mono (h.mono fun _ => And.right)⟩
  -- A sequence of exceptions would contradict local Lipschitz near an accumulation point.
  simp only [eventually_atTop]
  by_contra! bad
  choose t ht h using fun n : ℕ => bad n (by positivity) n
  obtain ⟨x, hx, φ, hφ, tx⟩ := hk.tendsto_subseq fun n => hb (t n)
  have tt := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have ta : Tendsto (a ∘ t ∘ φ) atTop (𝓝 x) := (tendsto_iff_of_dist
    ((hd.tendsto (.of_forall fun _ => dist_nonneg)).comp (tt.comp hφ.tendsto_atTop))).mpr tx
  obtain ⟨C, U, hU, lip⟩ := hf x hx
  have lim := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hφ.tendsto_atTop
  obtain ⟨n, ⟨⟨ha, ha'⟩, hb'⟩, le⟩ := (((ta.eventually (hp x hx)).and (ta hU)).and
    (tx hU) |>.and (lim.eventually (eventually_ge_atTop (C:ℝ)))).exists
  exact (h _ ha).not_ge ((lip.dist_le_mul _ ha' _ hb').trans
    (mul_le_mul_of_nonneg_right le dist_nonneg))

variable [FlowTheory]

theorem smooth_S {t : ℝ} (ht : 0 < t) {x : E} (hl : t < life x) (k : ℕ) :
    ContDiff ℝ k (S t x).bcf := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact ((analytic_point ht hl z).comp_of_eq
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).contDiffAt

variable [SpaceTheory]

theorem upgrade {a b : ℝ → E} {P : ProfileClass} {V : ℝ} (hv : 0 < V)
    {f g : ℝ → R3 → R3}
    (cf : ∀ᶠ s in atTop, Converted V (f s) (F 1 (a s)))
    (cg : ∀ᶠ s in atTop, Converted V (g s) (F 1 (b s)))
    (hb : ∀ s, b s ∈ P.poses)
    (hd : Decays fun s => dist (a s) (b s)) (k : ℕ) :
    ∃ δ : ℝ → ℝ, Decays δ ∧ ∀ᶠ s in atTop,
      ContDiff ℝ k (f s - g s) ∧ ∀ x, ‖iteratedFDeriv ℝ k (f s - g s) x‖ ≤ δ s := by
  -- Convert the last step into ordinary evolution.
  let r := V * exp (-1)
  let t := elapsed 1 / r^2
  have hr : 0 < r := mul_pos hv (Real.exp_pos _)
  have ht : 0 < t := div_pos (elapsed_pos.mpr one_pos) (sq_pos_of_pos hr)
  have eq : r^2 * t = elapsed 1 := mul_div_cancel₀ _ (by positivity)
  let w x := S t (dilate r x)
  have repr {u : R3 → R3} {x : E} (h : Converted V u (F 1 x)) :
      u = (V^2)⁻¹ • ((w x).bcf : R3 → R3) := by
    have e : w x = dilate V (F 1 x) := by
      rw [show w x = _ from S_dilate hr t x, eq, F_of_nonneg zero_le_one, dilate_dilate]
    funext y
    rw [Pi.smul_apply, e, bcf_dilate, h.eval, smul_smul V, ← sq, inv_smul_smul₀ (by positivity)]
  have hl {x : E} (hx : Regular 1 x) : t < life (dilate r x) := by
    rw [lt_life_dilate hr, eq]
    exact hx.2
  -- Analytic smoothing into jet sup norm.
  let j x := spatialJet k (w x)
  have reg (x) (hx : x ∈ P.poses) := (P.returning hx).regular 1 zero_le_one
  have anal (x) (hx : x ∈ P.poses) : AnalyticAt ℝ j x := by
    have h := (analytic_spatialJet ht (hl (reg x hx)) k).comp_of_eq
      ((analyticAt_const (v := t)).prod ((dilate r).analyticAt x)) rfl
    exact h
  obtain ⟨ha, dec⟩ := compact_compare P.compact hb
    (fun x hx => (anal x hx).contDiffAt.exists_lipschitzOnWith)
    (fun x hx => (reg x hx).eventually) hd
  refine ⟨_, dec.const_mul (norm_nonneg (V^2)⁻¹), ?_⟩
  filter_upwards [cf, cg, ha] with s hf hg hs
  have ha' := hl hs
  have hb' := hl (reg _ (hb s))
  have ca : ContDiff ℝ k (w (a s)).bcf := smooth_S ht ha' k
  have cb : ContDiff ℝ k (w (b s)).bcf := smooth_S ht hb' k
  rw [repr hf, repr hg, ← smul_sub]
  have diff : ContDiff ℝ k (⇑(w (a s)).bcf - ⇑(w (b s)).bcf) := ca.sub cb
  refine ⟨diff.const_smul (V^2)⁻¹, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply diff.contDiffAt,
    iteratedFDeriv_sub_apply ca.contDiffAt cb.contDiffAt, norm_smul]
  unfold w
  rw [← spatialJet_apply ht ha', ← spatialJet_apply ht hb', ← map_sub]
  exact mul_le_mul_of_nonneg_left ((norm_jetEval_le ..).trans_eq (dist_eq_norm ..).symm) (norm_nonneg _)

variable [PoseGeometry] {ν V n P : ℝ} {A : Set (Plume ν)} {p : Plume ν} {d : Frames A n}
  {h : ℝ → AncientLimits.Profile} {y : E}

theorem Frames.Image.jets (m : d.Image V h y) (u : Conversion ν V)
    (hp : p ∈ A) (g : p.Good n P) (hs : DecaysFour fun i => p.w i - rawState h 0) (k : ℕ) :
    ∃ δ : ℝ → ℝ, Decays δ ∧ ∀ᶠ s in atTop,
      let e := trackingError p h (d.pose p) (d.phase p) s
      ContDiff ℝ k e ∧ ∀ x, ‖iteratedFDeriv ℝ k e x‖ ≤ δ s := by
  let P' := m.pose.profile
  let G (s : ℝ) (x : R3) := d.pose p (rawState h (s-d.phase p) ((d.pose p)⁻¹ x))
  refine upgrade u.pos (f := p.Z) (g := G) ?_ ?_ (fun _ => P'.F_mem (m.fit_mem p) _)
    ((m.decay u hp g hs).shift (-1)) k
  · have ht := (tendsto_zoomTime p.T).eventually_const_le g.T_pos
    filter_upwards [ht, (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually ht]
      with s hs hs'
    simp only [id_eq] at hs'
    rw [Plume.Good.Z1, ← zoom_add hs' zero_le_one, neg_add_cancel_right]
    exact g.converted_Z u hs
  · refine Eventually.of_forall fun s => ?_
    rw [← (P'.returning (m.fit_mem p)).F_add, neg_add_cancel_right, m.evolve_fit]
    exact (m.unit _).rotated _

end

/-!
## Basin interior

Paper V §9.5. Use short-time smoothing to map a full H³ ball
into the high-regularity launch neighborhood. Pull back tracking
through this restart after conversion.
-/

section

variable [SpaceTheory] {ν : ℝ} {A : Set (Plume ν)}

/-- Entry after a short positive time. -/
theorem Starter.entry (h : Starter A) (hν : 0 < ν) (N : ℕ) :
    ∃ c : H, c.IsTest ∧ HasVanishingMoments N c.val ∧
      ∃ t > (0 : ℝ), ∀ᶠ f : H in 𝓝 c, t < lifeH ν f ∧
        ∃ p ∈ A, (SH ν t f).val = p.f := by
  obtain ⟨k, hk, seed, sol, _, r, hr, covers⟩ := h
  obtain ⟨b, ⟨bs, bd, bc, bm⟩, near⟩ :=
    Metric.mem_closure_iff.mp (HartleySpace.mem_closure_solenoidal N sol) r hr
  have eq := HartleySpace.coe_toWeight (Weight.polynomial_mono hk) b
  let c : H := ⟨HartleySpace.toWeight _ b, SpaceTheory.mem_Hsub.mpr (by rw [eq]; exact bs)⟩
  have e : (c.val : R3 → R3) = b := eq
  refine ⟨c, by rw [H.IsTest, e]; exact ⟨bd, bc⟩, by rw [e]; exact bm, ?_⟩
  -- Choose a time when the trajectory from b is still nearby in high norm.
  have k2 : 2 ≤ k := by omega
  have l := SobolevSolution.lwp ℝ (SobolevSolution.good_polynomial k2).1 hν 1
  obtain ⟨t, ht, ht', in_ball⟩ :
      ∃ t > (0 : ℝ), t < SobolevSolution.lifespan ν 1 b ∧ SobolevSolution.solution ν 1 b t ∈ Metric.ball seed r := by
    obtain ⟨T, hT, hT'⟩ := EReal.exists_between_coe_real (l.lifespan_pos b)
    have pos := EReal.coe_pos.mp hT
    have tend : Tendsto (SobolevSolution.solution ν 1 b) (𝓝[>] 0) (𝓝 b) := by
      have cw := l.continuous hT' 0 ⟨le_rfl, pos.le⟩
      have cw' := cw.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT pos)
      rw [ContinuousWithinAt, l.solution_zero] at cw'
      exact cw'
    refine Eventually.exists (f := 𝓝[>] (0:ℝ)) ?_
    filter_upwards [Ioc_mem_nhdsGT pos, tend (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball'.mpr near))] with t ht ht'
    exact ⟨ht.1, (EReal.coe_le_coe ht.2).trans_lt hT', ht'⟩
  -- High-order solution evaluated by the time-t map on H.
  obtain ⟨life_eq, cmp⟩ := SobolevSolution.compatible (SobolevSolution.good_polynomial (by decide : 2 ≤ 3))
    (SobolevSolution.good_polynomial k2) hν 1 (congrFun e)
  have hl : t < lifeH ν c := ht'.trans_eq life_eq.symm
  obtain ⟨G, hG⟩ := analytic_smoothing hν ht k
  have Gc : G c = SobolevSolution.solution ν 1 b t := HartleySpace.ext fun x => by
    rw [(hG c hl).2, coe_SH hν ht.le hl, (cmp t ht.le hl).2]
  -- An H-neighborhood enters the family.
  rw [← Gc] at in_ball
  refine ⟨t, ht, ?_⟩
  filter_upwards [eventually_lifeH hν hl,
    (hG c hl).1.continuousAt (Metric.isOpen_ball.mem_nhds in_ball)] with f hf near
  have ef := funext (hG f hf).2
  have sol : Solenoidal (G f) := by rw [ef]; exact H.solenoidal _
  have smooth : ∀ j, MemSob (.polynomial j) (G f) := by
    intro j
    obtain ⟨J, hJ⟩ := analytic_smoothing hν ht j
    rw [ef, ← funext (hJ f hf).2]
    exact ⟨_, .rfl⟩
  obtain ⟨p, hp, ep⟩ := covers _ sol near smooth
  exact ⟨hf, p, hp, HartleySpace.ext (congrFun (ep.trans ef).symm)⟩

omit [SpaceTheory] in
theorem Starter.nonempty (h : Starter A) : A.Nonempty := by
  obtain ⟨_, _, _, sol, smooth, _, hr, covers⟩ := h
  obtain ⟨p, hp, _⟩ := covers _ sol (by simpa) smooth
  exact ⟨p, hp⟩

variable [FlowTheory]

theorem Starter.opens (h : Starter A) (hν : 0 < ν)
    (C : ProfileClass) (mem : ∀ p ∈ A, ∀ f : H, f.val = p.f → ν⁻¹ • incl f ∈ C.basinE) :
    (interior C.basin).Nonempty := by
  obtain ⟨c, _, _, t, ht, ent⟩ := h.entry hν 0
  let e : H ≃ₜ H := .smulOfNeZero _ (inv_ne_zero hν.ne')
  refine ⟨e c, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← e.map_nhds_eq, Filter.mem_map]
  filter_upwards [ent] with f hf
  obtain ⟨hl, p, hp, eq⟩ := hf
  obtain ⟨a, ha, tr⟩ := mem p hp _ eq
  have ht' := (mul_pos hν ht).le
  change incl (ν⁻¹ • f) ∈ C.basinE
  rw [map_smul]
  refine ⟨undo (ν * t) 0 1 a, C.undo_mem ht' one_pos ha,
    Tracks.of_restart ht' ((lt_lifeH_iff hν).mp hl) one_pos ?_⟩
  rw [restart, translate_zero, S_incl_unit hν ht.le hl, dilate_one]
  exact tr

end

/-! ## Putting it together -/

public theorem storyTheory [SpaceTheory] [FlowTheory] [PoseGeometry] : StoryTheory where
  tell {ν n P V} hv hν hn hP {A} good starter locks := by
    have u : Conversion ν V := ⟨hv, hν⟩
    have pos := u.viscosity_pos
    have ne := starter.nonempty
    obtain ⟨d⟩ := locks.exists_frames ne hn hP.le good
    obtain ⟨h, realizes, envelope, starts⟩ := locks.exists_ancient ne pos hn hP.le good
    obtain ⟨y, m⟩ : ∃ y, d.Image V h y := by
      obtain ⟨_, _, _, _, _, lim⟩ := realizes
      obtain ⟨p, hp⟩ := ne
      exact d.exists_image u lim hp (good p hp) (starts p hp)
    have traces := fun p hp => m.unit_tracks u hp (good p hp) (starts p hp)
    have opens := starter.opens pos m.pose.profile fun p hp f hf => by
      refine ⟨_, ?_, traces p hp f hf⟩
      exact ⟨mul_pos pos (good p hp).T_pos, trivial, ⟨_, _, rfl⟩⟩
    exact ⟨ne, ⟨{
      toFrames := d
      h, realizes, envelope, starts
      periodic := m.periodic hv
      tracks p hp := m.tracking u hp (good p hp) (starts p hp)
      jets p hp := m.jets u hp (good p hp) (starts p hp)
      profile := m.pose.profile
      y
      mem := m.pose.mem_profile
      returns := m.returns
      unit s := (m.unit s).eval
      unit_tracks := traces
      opens
    }⟩⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
