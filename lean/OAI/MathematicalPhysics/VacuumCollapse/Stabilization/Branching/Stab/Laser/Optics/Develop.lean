module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.OpticsReel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Reservations
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Data
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

open scoped Names

open_stabilization_methods

/-!
# Developing the film from the filled wedge

Transfer of Ho2 estimates to the rim, across the filled region.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.Ultra SmoothBranching.Ultra Set Filter
open Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg Port.Control Port.Control.Base
open scoped Topology ContDiff SmoothBranching.FastInstances

/-! ## The covered region

We work on a fixed cap of the rim (off interaction diamonds);
the core on which to monitor transmission includes green and the
bridge reservations.
-/

lemma EchoSet.union {P} {U V} (h : EchoSet P U) (h' : EchoSet P V) :
    EchoSet P (U ∪ V) :=
  fun _ hx k => hx.imp (fun hx => h hx k) (fun hx => h' hx k)

variable [Base] [Layout]

section
variable (e : Cal.Env)

def distance (x : V 4) := sp x - (red e (x 0)).1

abbrev tick : V 4 := tx (P e) 0
abbrev lanes := (Layout.fleet e).lanes

def smoke := closure (Layout.fleet e).collision

def lab (N : Mold) := N.cap 0 \ smoke e

def focus := green e ∪ closure (reserve e)
end

lemma lanes_echo (e) : EchoSet (P e) (lanes e) := fun _ hx k => Fleet.add_mem_lanes hx k

lemma smoke_echo (e) : EchoSet (P e) (smoke e) := by
  apply EchoSet.closureSet
  let F := Layout.fleet e
  rintro x ⟨i, j, h⟩ k
  refine ⟨i, j+k, ?_⟩
  change x + F.step k - F.step (j+k) ∈ _
  rwa [F.step_add, add_sub_add_right_eq_sub]

variable {e : Cal.Env} {N M : Mold}

/-- Fixed lab data. -/
structure Stock (e : Cal.Env) (N : Mold) : Prop where
  pos : 0 < P e
  valid : e.θ.Valid
  built : N.Built (show0 e).ref
  small (x : V 4) : N.f x ≤ 2 → rad (sp x) < 0.122
  dist_cd : ContDiff ℝ ∞ (distance e)
  dist_per : Function.Periodic (distance e) (tick e)

def lit (χ : V 4 → ℝ) := interior {x | χ x = 1}

structure FilterOK (e : Cal.Env) (N : Mold) (χ : V 4 → ℝ) : Prop extends
    FinishMask (lab e N) (tick e) χ where
  focus_lit : focus e ⊆ lit χ

def filter (e : Cal.Env) (N : Mold) := Classical.epsilon (FilterOK e N)

namespace Stock

variable (s : Stock e N)
include s

lemma open_lab : IsOpen (lab e N) :=
  (isOpen_lt s.built.smooth.continuous continuous_const).sdiff isClosed_closure

omit s in
lemma core_lab {x} (hx : x ∈ lab e N) : x ∈ N.cap 2 := lt_trans (a := N.f x) hx.1 (by norm_num : (0 : ℝ) < 2)

lemma echo_lab : EchoSet (P e) (lab e N) := by
  have h : EchoSet (P e) (N.cap 0) := by
    rintro x hx k
    change N.f _ < 0
    rwa [periodic_shift (P := P e) s.built.periodic]
  exact h.inter (smoke_echo e).compl

lemma lab_echo {x : Hy (V 4)} (hx : Ev (x ∈ lab e N)) : ∃ y, Fill.Echo (P e) x y := by
  refine Fill.echo s.pos ?_
  have : Ev (‖sp x‖ ≤ 1) := hx.mono fun hx =>
    (norm_le_rad _).trans (le_trans (s.small _ (le_of_lt (show N.f _ < _ from core_lab hx))).le
      (by norm_num))
  ugrow [this]

lemma dist_jet {x : Hy (V 4)} (hx : Ev (x ∈ lab e N)) :
    AllJetAt .base 1 (distance e) x := by
  obtain ⟨y, hy⟩ := s.lab_echo hx
  exact fun _ => hy.jet s.dist_per ((s.dist_cd.of_le (by exact_mod_cast le_top)).contDiffAt)

lemma filter_ok [Layout.Suit] [Cal.SiteCore] [Cal.SiteData] [Hb.DAGAPI]
    (h : FloorPlan e) : FilterOK e N (filter e N) := by
  have hf : focus e ⊆ lab e N := by
    have hm (x) (hx : (sheet e).gap x ≤ 0) : N.f x < 0 := by
      obtain ⟨_, hp, hm⟩ := s.built.margin
      exact (hm x (hx.trans hp.le)).trans (by norm_num)
    rintro x (hx|hx)
    · exact ⟨hm _ (h.gap_green hx), h.collision_green.symm.notMem_of_mem_left hx⟩
    · exact ⟨hm _ (h.reserve_gap hx), h.collision_reserve.symm.notMem_of_mem_left hx⟩
  have closed : IsClosed (focus e) := h.green_web.closed.union isClosed_closure
  have echo : EchoSet (P e) (focus e) :=
    EchoSet.union h.green_web.period h.echo_reserve.closureSet
  obtain ⟨χ, hc, hp, -, off, hon⟩ := echo_separate s.pos
    s.open_lab.isClosed_compl s.echo_lab.compl closed echo
    (disjoint_compl_left.mono_right hf)
  apply Classical.epsilon_spec
  refine ⟨χ, ⟨⟨fun hx => off _ hx, hp, fun hx => ?_⟩, fun _ hx => mem_interior_iff_mem_nhds.mpr (hon _ hx)⟩⟩
  obtain ⟨y, hy⟩ := s.lab_echo hx
  exact fun _ => hy.jet hp ((hc.of_le (by exact_mod_cast le_top)).contDiffAt)

end Stock

variable {χ : V 4 → ℝ} {x : Hy (V 4)}

omit [Base] [Layout] in
lemma lit_one {x} (h : x ∈ lit χ) : χ =ᶠ[𝓝 x] (1 : V 4 → ℝ) :=
  mem_interior_iff_mem_nhds.mp h

lemma FilterOK.lab (h : FilterOK e N χ) : lit χ ⊆ lab e N :=
  fun _ hx => by
    by_contra hn
    exact zero_ne_one ((h.off hn).self_of_nhds.symm.trans (lit_one hx).self_of_nhds)

lemma FilterOK.lit_echo (h : FilterOK e N χ) : EchoSet (P e) (lit χ) :=
  EchoSet.interiorSet fun x hx k => (periodic_shift h.periodic x k).trans hx

/-! ## Joint gate and clearance -/

/-- The gate, in the original (larger) mold, at reference coordinates.
Its cap level is chosen for matching on the lab after small displacements;
its longitudinal barrier is the one used to fix the fill overlap. -/
def gate (e : Cal.Env) (M : Mold) := M.D (show0 e).view (-1) 0

structure GatePlan (e : Cal.Env) (M N : Mold) : Prop extends Stock e N where
  first : M.Built (show0 e).ref
  refines : N.Refines M
  license : (Layout.fleet e).License (show0 e) (Layout.ε e)
  tiny : M.rad < Layout.ε e

lemma GatePlan.openGate [MoldAPI] (h : GatePlan e M N) : IsOpen (gate e M) := by
  obtain ⟨_, -, hf⟩ := h.first.fit
  exact (hf.roomy_D (u := -1) (w := 0) (by norm_num) (by norm_num)).isOpen

/-- A point and its reference shadow, via one stage of the construction. -/
structure Warp (e : Cal.Env) (c : Hy View) (x z : Hy (V 4)) : Prop where
  shift : ‖z - x‖ ≲ pulse.σ
  time : Ev (z 0 = x 0)
  rates : Ev (c.r = (show0 e).rates)
  coord : Ev (c.coord x = (show0 e).view.coord z)

namespace Warp

variable {c : Hy View} {z : Hy (V 4)}
  (w : Warp e c x z) (h : GatePlan e M N) (hx : Ev (x ∈ lab e N))
include w h hx

lemma shadow_cap : Ev (z ∈ M.cap (-1)) := by
  obtain ⟨y, hy⟩ := h.lab_echo hx
  have le : M.f y ≤ -2 := (hy.map h.first.periodic h.first.smooth.continuous.continuousAt).le (.const _)
    (hx.mono fun hx => (h.refines.thin (le_of_lt (Stock.core_lab hx))).le)
  have hs : Near (𝓝 0) (z-x) := near_nhds_iff.mpr (by simp only [dist_zero_right]; ugrow [σ_small, w.shift])
  have hz : Fill.Echo (P e) z y := by simpa using hy.add hs
  exact (hz.map h.first.periodic h.first.smooth.continuous.continuousAt).ev
    (gt_mem_nhds (le.trans_lt (by norm_num)))

lemma gate_iff : Ev (z ∈ gate e M ↔ x ∈ N.D c 2 0) := by
  filter_upwards [w.shadow_cap h hx, w.rates, w.coord, hx] with i hz hr hc hx
  rw [gate, Mold.mem_D, Mold.mem_D, and_iff_right hz, and_iff_right (Stock.core_lab hx)]
  change c.r = (show0 e).view.r at hr
  simp only [View.v, View.ρ, hc, hr, h.refines.rad, h.refines.hi, h.refines.δ]

lemma through [MoldAPI] (hz : Ev (z ∈ gate e M)) : Ev (x ∈ M.D c 1 1) := by
  obtain ⟨_, -, hf⟩ := h.first.fit
  filter_upwards [hz, w.rates, w.coord, hx] with i hz hr hc hx
  have hn : (show0 e).view.coord z ≠ 0 := by
    intro h0
    have hρ : (show0 e).view.ρ z = 0 := by
      simp [View.ρ, h0, Frame.Rates.rho, show sp (0 : V 3) = 0 from rfl]
    have hk := ((M.mem_D _ _ _ _).mp hz).2 (by simpa [h0] using h.first.rad_pos.le)
    simp [View.v, h0, hρ] at hk
  have hz' : z ∈ M.D (show0 e).view 1 1 := hf.nested (u := -1) (w := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (subset_closure hz) hn
  change c.r = (show0 e).view.r at hr
  rw [Mold.mem_D]
  refine ⟨(h.refines.thin (le_of_lt (Stock.core_lab hx))).trans (by norm_num), ?_⟩
  simpa only [View.v, View.ρ, hc, hr] using ((M.mem_D _ _ _ _).mp hz').2

lemma clearance : Ev (pulse.a ≤ ‖distance e x‖ → z ∈ closure (lanes e) → z ∈ gate e M) := by
  have hs : pulse.σ ≺[pulse.sub] pulse.a := by ugrow [pulse.a_pos, pulse.a_sub, pulse.σ_sub]
  have hs' : Ev (‖z-x‖ < pulse.a) := by ugrow [hs, pulse.a_pos, w.shift]
  filter_upwards [w.time, w.shadow_cap h hx, hs'] with i ht hz hs ha hl
  rcases h.license.clearance h.first h.tiny (u := -1) (w := 0)
      (by norm_num) (by norm_num) ⟨hl, hz⟩ with hl | hl
  · exact hl
  change sp z = (red e (z 0)).1 at hl
  rw [ht] at hl
  rw [distance, ← hl, norm_sub_rev] at ha
  exact (hs.not_ge (ha.trans (norm_sp_le (z-x)))).elim

end Warp

/-! ## Chamber films -/

section
omit [Base] [Layout]
open SmoothBranching.Gauge Branching.Ground SmoothBranching.Ground
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {n k : ℕ}

lemma cube_tends {I : Type*} {l : Filter I} {f : I → V 4 → Y} {g : V 4 → Y}
    (hf : (ofNorm.cube k univ).Tendsto f l g) (hg : (ofNorm.cube k univ).mem g)
    (hn : n < k) (x) : TendsCAt n l f g x := by
  obtain ⟨_, hg⟩ := hg
  refine TendsCAt.of_tendsto_jnorm_sub
    ((cube_contDiffOn (cube_of_le hg hn) isOpen_univ).contDiffAt univ_mem) ?_ ?_
  · filter_upwards [tendsto_fst.eventually (hf _ zero_lt_one)] with ⟨i, x⟩ hi
    have h := (ofNorm_valid.cube _ _).add hi hg
    rw [sub_add_cancel] at h
    exact (cube_contDiffOn (cube_of_le h hn) isOpen_univ).contDiffAt univ_mem
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [tendsto_fst.eventually (hf _ (half_pos he))] with ⟨i, x⟩ hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
    exact lt_of_le_of_lt (cube_jnorm (cube_of_le hi hn) isOpen_univ (mem_univ _))
      (half_lt_self he)

def recording {X Y : Type*} (u : X → Ground Y) (du : X → X → Ground Y) : Reel X Y :=
  (fun p => (u p).uncurry, fun p v => (du p v).uncurry)

lemma jets_sound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Ground Y} {du : X → X → Ground Y} {T : Set X} {p}
    (h : Jets (Iso k univ) T u du) (hp : p ∈ T) (hn : n < k) (x) :
    Sound n (recording u du) p x := by
  have h' : Jets (ofNorm.cube k univ) T (recording u du).1 (recording u du).2 :=
    h.map_gauge (q' := ofNorm.cube k univ) Fill.flatten zero_lt_one (by
      intro x r h
      rw [mul_one]
      exact h)
  exact ⟨cube_tends (h'.cont p hp) (h'.mem p hp) hn _,
    fun v => cube_tends (h'.slope p hp v) (h'.mem' p hp v) hn _⟩

end

section
variable [Keys] [Album.Base]

abbrev depth (e : Cal.Env) := e.θ.xt / 11

def footage (a : Arc e (Band e.θ)) : Hy (Reel (Cue e) (Ten ℝ)) :=
  recording (fun p => (a.fn p).u) (fun p v => (a.vel p v).u)

def leader (e : Cal.Env) : Hy (Reel (Cue e) (Ten ℝ)) :=
  footage ((Album.guide e).map Album.band)

/-- Campaign screening, at depth fixing the derivatives available for
monitoring markings *and picking*. The leader can vary (input tilt). -/
def Split (N : Mold) (r : ℝ) (b : Hy (Reel (Cue e) (Ten ℝ))) (a : Arc e (Band e.θ))
    (f : Hy (Reel (Cue e) (Ten ℝ))) : Prop :=
  Screened (depth e) (lab e N) (tick e) r (distance e) (lanes e) (footage a - b) f

variable {p : Hy (Cue e)} {r : ℝ} {a : Arc e (Band e.θ)}

omit [Base] [Layout] [Album.Base] in
lemma footage_sound [Cusp.Engine] {τ R n zone order}
    (h : Round τ R a r n zone order) (hp : Disk r p) (hn : depth e < order) :
    Ev (∀ x, Sound (depth e) (footage a) p x) :=
  (h.u_jets.and hp).mono fun h => jets_sound h.1 (by simpa using h.2) hn

/-- Input from the exterior description. The fast profile is a joint
function; we don't request separate velocity estimates. -/
structure Negative (e : Cal.Env) (M : Mold) (c : Hy (Cue e → View))
    (a : Arc e (Band e.θ)) (Z : Hy (Cue e → V 4 → V 4))
    (fast : Hy (Cue e → V 4 → Ten ℝ)) : Prop where
  warp {p : Hy (Cue e)} (hp : Disk 6 p) (x : Hy (V 4)) : Warp e (c p) x (Z p x)
  cont {p : Hy (Cue e)} (hp : Disk 6 p) (x : Hy (V 4)) :
    Ev (ContinuousAt (joint Z) (p, x))
  periodic {p : Hy (Cue e)} (hp : Disk 6 p) :
    Ev (Function.Periodic (c p).coord (tick e))
  field {p : Hy (Cue e)} {x : Hy (V 4)} (hp : Disk 6 p)
      (hx : Ev (x ∈ M.D (c p) 1 1 \ smoke e)) :
    Ev (fast p (x + tick e) = fast p x) ∧
    Ev (Z p x ∉ lanes e → fast p x = 0) ∧
    ReadyToTaper (depth e) (distance e) (footage a - leader e) fast p x
  origin {x : Hy (V 4)} (hx : Ev (x ∈ M.D (c 0) 1 1 \ smoke e)) :
    Ev (fast 0 x = 0)

variable [Cusp.Engine] {c : Hy (Cue e → View)} {a' : Arc e (Band e.θ)}

/-- Input from both rounds (aside from exterior description). -/
structure Spool (e : Cal.Env) (M N : Mold) (c : Hy (Cue e → View))
    (a a' : Arc e (Band e.θ)) : Prop extends GatePlan e M N where
  grown : Fill.Grown (show0 e).toTake (show0 e).ref M N c a a'
  leader_sound (p : Hy (Cue e)) (x : Hy (V 4)) : Ev (Sound (depth e) (leader e) p x)

namespace Spool
open scoped SmoothBranching.Ultra.UPar

variable (s : Spool e M N c a a') (hp : Disk 6 p)
include s hp

lemma sound (x : Hy (V 4)) :
    Ev (Sound (depth e) (footage a'-leader e) p x) := by
  have hn : depth e < e.θ.sound := by
    unfold depth Turf.xt Turf.sound
    upar at s.valid.tower
  exact ((footage_sound s.grown.round hp hn).and (s.leader_sound p x)).mono fun h =>
    LocalJet.minus (h.1 x) h.2

lemma out (hx : Ev (x ∈ N.cap 2 \ N.D (c p) 2 0)) :
    Hushed (depth e) (footage a'-leader e) p x := by
  have hn : depth e ≤ e.θ.S / 20 := by unfold depth Turf.xt; omega
  have h := s.grown.extension p hp
  exact ⟨s.sound hp x,
    Lull.of_le ⟨(h.leading _ hx).cd, (h.leading _ hx).tiny⟩ hn,
    fun {v} hv =>
      let k := h.leading_grad (.tangent v) hv _ hx
      Lull.of_le ⟨k.cd, k.tiny⟩ hn⟩

variable {Z : Hy (Cue e → V 4 → V 4)} {fast : Hy (Cue e → V 4 → Ten ℝ)}
  (h : Negative e M c a Z fast) (hx : Ev (x ∈ lab e N))
include h hx

lemma gate_iff : Ev (Z p x ∈ gate e M ↔ x ∈ N.D (c p) 2 0) :=
  (h.warp hp x).gate_iff s.toGatePlan hx

lemma gate_echo : Ev (Z p (x+tick e) ∈ gate e M ↔ Z p x ∈ gate e M) := by
  have hx' : Ev (x+tick e ∈ lab e N) := hx.mono fun hx =>
    (echoSet_periodic.mp s.echo_lab x).mpr hx
  filter_upwards [s.gate_iff hp h hx', s.gate_iff hp h hx, h.periodic hp, hx', hx]
    with i he' he hc hx' hx
  rw [he', he, Mold.mem_D, Mold.mem_D, and_iff_right (Stock.core_lab hx'),
    and_iff_right (Stock.core_lab hx)]
  simp only [View.v, View.ρ, hc x]

lemma through [MoldAPI] (hz : Ev (Z p x ∈ gate e M)) :
    Ev (x ∈ M.D (c p) 1 1 \ smoke e) :=
  ((h.warp hp x).through s.toGatePlan hx hz).and (hx.mono fun hx => hx.2)

lemma same (hz : Ev (Z p x ∈ gate e M)) :
    Ev ((footage a').1 p x = (footage a).1 p x) :=
  ((s.grown.extension p hp).same.and ((s.gate_iff hp h hx).and hz)).mono fun h => h.1.u (h.2.1.mp h.2.2)

variable [MoldAPI]

lemma same_near (hz : Ev (Z p x ∈ gate e M)) :
    Ev (joint (footage a').1 =ᶠ[𝓝 (p, x)] joint (footage a).1) := by
  have hs : Ev (∀ p, ‖p‖ < 6 → ∀ x ∈ lab e N, Z p x ∈ gate e M →
      (footage a').1 p x = (footage a).1 p x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hx => ev_imp.mpr (s.same hp h hx)
  unfold Disk at hp
  filter_upwards [hs, h.cont hp x, hp, hx, hz] with i hs hc hp hx hz
  filter_upwards [continuous_fst.norm.continuousAt (gt_mem_nhds hp),
    continuous_snd.continuousAt (s.open_lab.mem_nhds hx),
    hc (s.openGate.mem_nhds hz)]
  exact fun _ hp hx hz => hs _ hp _ hx hz

lemma here : TaperHere (depth e) (distance e) (lanes e) (gate e M)
    (tick e) Z (footage a'-leader e) fast p x where
  dist_jet := s.dist_jet hx _
  cont := h.cont hp x
  time := (h.warp hp x).time
  shift := (h.warp hp x).shift
  echo := s.gate_echo hp h hx
  clear := (h.warp hp x).clearance s.toGatePlan hx
  sound := s.sound hp x
  fast_echo := ev_imp.mpr fun hz => (h.field hp (s.through hp h hx hz)).1
  support := ev_imp.mpr fun hz => (h.field hp (s.through hp h hx hz)).2.1
  in_wedge hz := by
    obtain ⟨hc, hd, hw, he⟩ := (h.field hp (s.through hp h hx hz)).2.2
    exact ⟨hc, hd, hw, he.congr ((s.same_near hp h hx hz).mono fun he =>
      (he.sub (EventuallyEq.refl _ (joint (leader e).1))).sub (EventuallyEq.refl _ (joint fast)))⟩
  out_wedge hz := s.out hp ((hx.and ((s.gate_iff hp h hx).and hz)).mono fun h =>
    ⟨Stock.core_lab h.1, mt h.2.1.mpr h.2.2⟩)

omit hp hx

/-- The splitting exists, even though the round has been filled and may no
longer have high joint regularity away from the exterior profile. -/
theorem split : ∃ f, Split N 6 (leader e) a' f := by
  have hat : Taper (depth e) (distance e) (lanes e) (gate e M)
      (tick e) (lab e N) 6 Z (footage a'-leader e) fast :=
    ⟨s.open_lab, s.openGate, s.dist_per, by unfold depth Turf.xt; upar at s.valid.tower,
      ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr fun hz =>
        h.origin (s.through (p := 0) (.of_forall (by intro; norm_num)) h hx hz),
      fun hp hx => s.here hp h hx⟩
  exact ⟨_, hat.screened⟩

end Spool
end

/-! ## Aperture for readout

Polish, and read where the real and slow films still coincide.
This set is a `Sleeve`; near the reserved sets the only obstacle
is a flare of fast support. This will let us read in a neighborhood
of the base bridges, in the moving tip slot, and (especially) on the
*moved* protected web.
-/

structure Sleeve (e : Cal.Env) (U : Hy (Set (V 4))) : Prop where
  isOpen : Ev (IsOpen U)
  echo : Ev (EchoSet (P e) U)
  sub : Ev (U ⊆ keyhole)
  flare {x₀ : V 4} {x : Hy (V 4)} (h : x₀ ∈ focus e) (hx : Near (𝓝 x₀) x)
    (hn : Ev (x ∉ U)) : Flare (distance e) (lanes e) x

lemma Flare.shadow {x₀} (f : Flare (distance e) (lanes e) x) (hx : Near (𝓝 x₀) x) :
    x₀ ∈ closure (lanes e) := by
  obtain ⟨-, z, hz, hs⟩ := f
  have : Near (𝓝 x₀) z := hx.trans_dist (near_zero_iff.mpr (by simp only [dist_eq_norm']; ugrow [hs, σ_small]))
  exact isClosed_closure.mem_of_tendsto this (hz.mono fun h => h.1)

omit [Base] [Layout] in
lemma σ_a : pulse.σ ≺ pulse.a := by
  have hs : pulse.σ ≺[pulse.sub] pulse.a := by ugrow [pulse.a_pos, pulse.a_sub, pulse.σ_sub]
  ugrow [hs]

omit [Base] [Layout] in
lemma a_small : pulse.a ≺ 1 := by ugrow [pulse.a_sub]

section
variable [Layout.Suit] [Cal.SiteCore] [Cal.SiteData]
    [Hb.DAGAPI] [Hb.EndAPI]

lemma FloorPlan.red_continuous (h : FloorPlan e) : Continuous (red e) :=
  h.initial_red ▸ h.setup.original.continuous_red

lemma FloorPlan.red_near (h : FloorPlan e) {t₀} {t : Hy ℝ}
    (ht : Near (𝓝 t₀) t) :
    Near (𝓝 (red e t₀)) (red e t) :=
  ht.map_nhds h.red_continuous.continuousAt

namespace Sleeve

variable {U : Hy (Set (V 4))} (s : Sleeve e U) (h : FloorPlan e)
include s h

omit [Hb.DAGAPI] [Hb.EndAPI] in
lemma halo {x₀} (hm : x₀ ∈ closure (reserve e)) (hx : Near (𝓝 x₀) x) :
    Ev (x ∈ U) := by
  by_contra hn
  exact h.lanes_reserve.symm.notMem_of_mem_left hm
    ((s.flare (.inr hm) hx (ev_not.mpr hn)).shadow hx)

omit [Hb.DAGAPI] [Hb.EndAPI] in
lemma margin {x₀} (hm : x₀ ∈ closure (reserve e)) :
    ∀ᶠ z : UIdx × V 4 in uf ×ˢ 𝓝 x₀, z.2 ∈ @U z.1 := by
  exact (eventually_prod_near (· ∈ U)).mpr fun _ => s.halo h hm

lemma tube : Ev (∀ t y, ‖y - (red e t).1‖ < pulse.a → tx t y ∈ U) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨k, t₀, ht⟩ := adjustTime h.pos t
  have hy' : Ev (‖distance e (tx (t + k * P e) y)‖ < pulse.a) := hy.mono fun hy => by
    rwa [distance, sp_tx, tx_zero, h.period_red.int_mul]
  have near : Near (𝓝 (red e t₀).1) y :=
    (h.red_near ht).fst.trans_dist (near_zero_iff.mpr (by
      simp only [distance, sp_tx, tx_zero] at hy'
      simp only [dist_eq_norm']
      vgrow [hy', a_small]))
  by_contra hn
  have f := s.flare (.inl (h.valid.contains t₀)) (nearTX ht near)
    (by filter_upwards [ev_not.mpr hn, s.echo] with i hi he; rwa [tx_echo, he.add_mem])
  exact (ev_not.mp (hy'.mono fun hy => hy.not_ge)) f.1

attribute [local instance] makeThreats in
lemma grazes : Grazes (red e) (green e) pulse.a Uᶜ := by
  intro t₀ y₀ t y hm ht hy hn
  have f := s.flare (.inl hm) (nearTX ht hy) hn
  have he := h.tangent_green ⟨f.shadow (nearTX ht hy), hm⟩
  have he : y₀ = (red e t₀).1 := by simpa [Ray.source] using he
  subst y₀
  obtain ⟨ha, z, hz, hs⟩ := f
  simp only [distance, sp_tx, tx_zero] at ha
  let d : Hy (V 3) := sp z - (red e t).1
  let r : Hy (V 3) := y - (red e t).1
  have hgap : ‖r - d‖ ≺ ‖r‖ := by
    simp only [d, r, sub_sub_sub_cancel_right]
    have h : Ev (‖y - sp z‖ ≤ ‖z - tx t y‖) := .of_forall (by
      intro; rw [norm_sub_rev]
      simpa only [sp_sub, sp_tx] using norm_sp_le (z - tx t y))
    vgrow [h, ha, hs, σ_a, pulse.a_pos]
  have hr : ‖r‖ ≺ 1 := near_zero_iff.mp (by simpa using (hy.sub (h.red_near ht).fst).norm)
  have hb : (red e t).2 ⬝ᵥ d ≺₀ ‖d‖ := by
    intro c hc
    obtain ⟨δ, hδ, h⟩ := h.layout.safe.tangent _ hc
    have hd : Ev (‖d‖ < δ) := by vgrow! [hr, hgap, hδ]
    filter_upwards [hz, hd] with i hz hd
    rw [abs_of_nonneg (norm_nonneg _)]
    rw [tx_zero] at hz
    exact h t _ (by rw [← hz.2, tx_sp]; exact hz.1) hd
  have hgr : (red e t).2 ⬝ᵥ r ≺ ‖r‖ := by
    apply grazing_shift (x := d) _ _ (near_norm_le (h.red_near ht).snd)
    · vgrow! [hb, hgap]
    · vgrow! [hgap]
  exact ⟨rfl, by ugrow [ha, pulse.a_pos], hgr⟩

omit [Hb.DAGAPI] [Hb.EndAPI] in
lemma keeps [Cal.HeaderFace] : Ev (reserve e ⊆ U) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨k, t₀, ht⟩ := adjustTime h.pos (x 0)
  obtain ⟨y, hy⟩ := exists_near_of_norm_le
    (hx.mono fun h' => (norm_le_rad _).trans (h.rad_lt (h.reserve_gap (subset_closure h'))).le)
  have near : Near (𝓝 (tx t₀ y)) (x + tx (k * P e) 0) :=
    (nearTX ht hy).congr (.of_forall (by intro;rw [tx_echo, tx_sp]))
  have m := s.halo h (isClosed_closure.mem_of_tendsto near
    (hx.mono fun hx => subset_closure (h.echo_reserve hx _))) near
  exact (s.echo.and m).mono fun h => (h.1.add_mem _ _).mp h.2

end Sleeve

end

variable [Keys]
abbrev Rush (e : Cal.Env) := Hy (Reel (Cue e) (Ten ℝ))

/-- Periodic local jets along an arc. -/
structure Projectible (r : ℝ) (b : Rush e) : Prop where
  sound {p : Hy (Cue e)} (hp : Disk r p) : Ev (∀ x, Sound (depth e) b p x)
  per {p : Hy (Cue e)} (hp : Disk r p) : Ev (Function.Periodic (b.1 p) (tick e))

variable {r : ℝ} {u b f : Rush e} {p : Hy (Cue e)}

omit [Layout] in
lemma Projectible.per_vel (h : Projectible r u) (hp : Disk r p) :
    Ev (∀ v, Function.Periodic (u.2 p v) (tick e)) := by
  have all : Ev (∀ q, ‖q‖ < r → Function.Periodic (u.1 q) (tick e)) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.per
  unfold Disk at hp
  filter_upwards [h.sound hp, hp, all] with i hs hp all
  exact velocity_periodic hs (by
    filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hp)]
    exact all)

/-- The global slow film. -/
def air (N : Mold) (u b f : Rush e) : Rush e :=
  polish (filter e N) u b f

def aperture (u a : Rush e) (p : Hy (Cue e)) : Hy (Set (V 4)) :=
  keyhole ∩ interior {x | u.1 p x = a.1 p x ∧ ∀ v, u.2 p v x = a.2 p v x}

omit [Layout] in
lemma Projectible.echo (h : Projectible r u) (ha : Projectible r b) (hp : Disk r p) :
    Ev (EchoSet (P e) (aperture u b p)) := by
  filter_upwards [h.per hp, ha.per hp, h.per_vel hp, ha.per_vel hp] with i h ha hv hva
  refine EchoSet.inter ?_ (EchoSet.interiorSet ?_)
  · intro x hx k
    change rad (sp _) < _
    rwa [sp_add, sp_tx, add_zero]
  · rintro x ⟨h1, h2⟩ k
    constructor
    · rwa [periodic_shift h, periodic_shift ha]
    · intro v
      rw [periodic_shift (hv v), periodic_shift (hva v)]
      exact h2 v

structure Projected (N : Mold) (r : ℝ) (u b f : Rush e) : Prop extends Projectible r u where
  lab : FilterOK e N (filter e N)
  mask : focus e ⊆ keyhole
  leader : Projectible r b
  split : Screened (depth e) (Optics.lab e N) (tick e) r (distance e) (lanes e) (u-b) f
  origin : Ev (u.1 0 = b.1 0)

namespace Projected

variable (h : Projected N r u b f)
include h

lemma hushed (hp : Disk r p) (x : Hy (V 4)) :
    Hushed (depth e) (air N u b f - b) p x :=
  h.split.polish_hushed h.lab.toFinishMask hp x

lemma air_origin : Ev ((air N u b f).1 0 = b.1 0) :=
  h.split.polish_origin h.lab.toFinishMask (h.origin.mono fun h x _ => congrFun h x)

lemma projectible : Projectible r (air N u b f) where
  sound hp := by
    refine ev_forall.mpr fun x => ?_
    filter_upwards [(h.hushed hp x).sound, h.leader.sound hp] with i hh hb
    rw [← sub_add_cancel (air N u b f) b]
    exact LocalJet.plus hh (hb x)
  per hp := h.split.polish_shift h.lab.toFinishMask hp (h.per hp) (h.leader.per hp)

lemma sleeve (hp : Disk r p) : Sleeve e (aperture u (air N u b f) p) where
  isOpen := .of_forall (open_keyhole.inter isOpen_interior)
  echo := h.echo h.projectible hp
  sub := .of_forall (by intro; exact inter_subset_left)
  flare hm hx hn := by
    have hl := hx.mem (isOpen_interior.mem_nhds (h.lab.focus_lit hm))
    apply (h.split.polish_same hp (hl.mono fun hx => h.lab.lab hx)
      (hl.mono fun hx => lit_one hx)).resolve_left
    intro he
    exact ev_not.mp hn (((hx.mem (open_keyhole.mem_nhds (h.mask hm))).and he).mono fun h =>
      ⟨h.1, mem_interior_iff_mem_nhds.mpr h.2⟩)

end Projected

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
