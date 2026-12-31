module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Port
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.After
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Lamps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.High
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.RetardedGlass
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

open scoped Names

open_stabilization_methods

/-!
# Campaign data: west

Gathering inputs for the Solar criteria on the West arc.
Cover the aperture cone, its complement, and their possibly delicate overlap.
We need agreement at two levels:

* rough C¹ information away from vertices, C⁰ at vertices; also, the detailed
  burst in C¹ on vertex halos.
* local parametrices for the large potential from second derivatives.

On the aperture (`pool`) we have exact germ equality if strictly inside; off,
there is high order agreement directly with the reference (so no large potential).
To have local parametrices we must stick to one plan on a whole halo.
A key ingredient is mold promotion, which deals with points on the edge: there
is aperture analysis available on both sides of the reference pool boundary
(except on the red ray). We must be careful: a halo at that edge has both points
where we have equality of germs and ones where we don't. But at the edge the
aperture analysis itself yields smallness even in C² via the layout clearance; the
lane stays away. A large potential would only need the halo when strictly inside.
Thus the edge works with the trivial plan too.

The red ray needs its own analysis, where we make available a specific in/out criterion.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.RealArith SmoothBranching.Ultra.Grow
  SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open Cal (Env)
open Port.Control.Base (show0)
open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Ray.Layout
open Branching.Stab.Laser.GlobalK (key)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma reach_sound {θ : Turf} (h : θ.Valid) : reachOrder ≤ θ.sound := by
  unfold reachOrder Turf.sound
  upar at h.tower

lemma gyro_base [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.On) :
    Gyre pulse τ.P reachOrder τ.u :=
  (Gyre.reference (le_trans (by decide) (reach_sound h.valid))
    (one_pos.trans_le h.one) h.periodic.u h.per h.sound).of_le
    (reach_sound h.valid) (by decide)

lemma gyro_round [Cusp.Engine] [Keys] {e : Env} {τ : Take e.θ} {a : Arc e (Band e.θ)}
    {R r : ℝ} {n k : ℕ} {zone : Hy (Cue e) → Hy (Set (V 4))}
    (g : Round τ R a r n zone k) (h : τ.On) {p : Hy (Cue e)} (hp : Ev (‖p‖ < r)) :
    Gyre pulse τ.P reachOrder ((a.fn p).u) :=
  Gyre.of_le {
    pos := one_pos.trans_le h.one
    ample := le_trans (by decide) (reach_sound h.valid)
    periodic := (g.time p hp).mono fun e => e.u
    per := (g.chair p hp).per
    poly := (g.chair p hp).u
  } (reach_sound h.valid) (by decide)

lemma WakeI.rise_on [Cusp.Engine] {θ : Turf} {τ : Take θ} {u : Hy SkyField} {bad : Set (V 4)}
    (hw : WakeI pulse τ.P τ.setup bad τ.u u) (h : τ.On) :
    Rise pulse τ.P ki τ.scene τ.u u τ.scene.xi := by
  rw [h.shrink]
  exact hw.rise h.studio.setup h.studio.good

section

variable [Base] {e : Env}

section Base
variable [Requested] [Cusp.Engine]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI]

lemma deck (he : Requested.valid e) : Decking e false (show0 e) :=
  (RenderBaseAPI.rendered he).bare.deck

lemma on (he : Requested.valid e) : (show0 e).On :=
  (deck he).duet.play

end Base

variable [Layout]

abbrev Wakes (e : Env) := WakeI pulse (show0 e).P (show0 e).setup (fleet e).vertices (show0 e).u
abbrev LitWest (e : Env) :=
  SunnyI pulse (show0 e).P (show0 e).setup (fleet e).vertices (show0 e).u

lemma Wakes.early [Cusp.Engine] {u : Hy SkyField} (w : Wakes e u) (h : (show0 e).On) :
    Early e u where
  studio := w.cooling.studioI h.studio
  close x hx := (w.rise_on h).toWakeTrace.value x hx
  metric x hx := (w.rise_on h).metric x hx
  sensor x hx := (w.rise_on h).touch x hx

section

variable [Keys]

omit [Base] [Layout] in
lemma widens {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4)) : Ev (‖p‖ < 6) :=
  hp.mono fun h => h.trans (by norm_num)

omit [Base] [Layout] in
lemma finite_cue {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4)) : ‖p‖ ≲ 1 := by
  exact ⟨5.4, by norm_num, hp.mono fun h => by simpa using h.le⟩

abbrev west [Next.West] (p : Hy (Cue e)) : Hy SkyField := ((Next.West.arc e).fn p).u
abbrev aper [Aperture.Data] (p : Hy (Cue e)) : Hy SkyField := ((Aperture.band e).fn p).u
abbrev fill [Fill.Data] (p : Hy (Cue e)) : Hy SkyField := ((Fill.arc e).fn p).u
abbrev guide [Album.Base] (p : Hy (Cue e)) : Hy SkyField := ((Album.guide e).fn p).band.u

variable [Requested] [Cusp.Engine]
  [Album.Base] [Suit] [Plan]
  [Aperture.Data] [Exterior.Mount] [Exterior.Wrap.Data]
  [Fill.Rim] [Fill.Data] [Next.West]

/-- The hypotheses on the campaign at the West stage, gathered so we can streamline
the instance contexts of downstream lemmas. -/
structure Panorama (p : Hy (Cue e)) : Prop where
  he : Requested.valid e
  hp : Ev (‖p‖ < 5.4)
  on : (show0 e).On
  core : (key e).Core
  framed : (fleet e).Framed
  license : (fleet e).License (show0 e) (ε e)
  away {x} : x ∈ (fleet e).lanes → x ∉ Ray.source (show0 e).site.shell
  locus : Disjoint (closure (fleet e).collision) (show0 e).setup.locus
  plan : Plan.Good e
  grown : Fill.Grown (show0 e).toTake (show0 e).ref (Plan.mold e) (Fill.rim e)
    (Aperture.view e) (Aperture.band e) (Fill.arc e)
  pose : Exterior.Wrap.Pose e (Exterior.board e) (show0 e).ref (Suit.beam e).φ p
  good : Next.West.Good e
  zero : (Album.Base.zero e).band.u = (show0 e).u
  tone : Fill.Tone (show0 e).toTake (Album.Base.beam e p).band

section
variable [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI]
  [Optics.Threats] [Basic] [Wedges] [World] [Plan.API]
  [Fill.Aux] [Fill.API] [Exterior.Wrap.API] [Next.West.API]
  [Album.Media] [GlobalK.TableAPI]

theorem panorama (he : Requested.valid e) {p : Hy (Cue e)}
    (hp : Ev (‖p‖ < 5.4)) : Panorama p where
  he := he
  hp := hp
  on := on he
  core := GlobalK.core he
  framed := Basic.framed he
  license := Wedges.license he
  away := (World.valid he).safe.full.away
  locus := (World.valid he).locus
  plan := Plan.good he
  grown := Fill.grown he
  pose := (Exterior.Wrap.API.metadata he).pose p (widens hp)
  good := Next.West.good he
  zero := congrArg (fun r : Run e.θ => r.u) (Album.Media.good he).base
  tone := Fill.API.beam he p (finite_cue hp)

end

end

end

/-! ## Geometry at standard points -/

/-- Approach a vertex along the incident central ray. -/
lemma vertex_lane {n : ℕ} {f : Fleet n} (g : f.Geometry) {x : V 4}
    (hx : x ∈ f.vertices) : x ∈ closure f.lanes := by
  obtain ⟨i, k, h⟩ := hx
  rw [sub_eq_iff_eq_add.mp h, ← f.center_zero]
  have center : f.place i 0 (f.clock i 0) = f.center i 0 := f.place_vertex i 0
  rw [← center]
  have cont : ContinuousAt (f.place i 0) (f.clock i 0) := by
    have past := g.seam_pass i .back g.zero_label
    have q := past.through.lives.sub left_mem_uIcc
    exact q.base_deriv.continuousAt
  refine mem_closure_of_tendsto
    ((cont.tendsto.add_const (f.step k)).mono_left
      (nhdsWithin_le_nhds (s := Iio (f.clock i 0)))) ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  refine ⟨i, k, .back, 0, ?_⟩
  unfold Fleet.Echo
  simpa only [add_sub_cancel_right] using (g.past i g.zero_label hτ).on

open Branching.Wedge SmoothBranching.Wedge
open Fill (rim)

/-- On the cap zero, this is the reference WD condition. -/
abbrev well [Base] [Fill.Rim] (e : Env) := (rim e).D (show0 e).ref.view 2 0

/-- Current WD condition. -/
abbrev pool [Keys] [Aperture.Data] [Fill.Rim] {e : Env} (p : Hy (Cue e)) :
    Hy (Set (V 4)) :=
  (rim e).D (Aperture.view e p) 2 0

lemma D_ne {m : Mold} {c : View} {u w : ℝ} {x : V 4}
    (hr : 0 ≤ m.rad) (hx : x ∈ m.D c u w) : c.coord x ≠ 0 := by
  intro h
  rw [Mold.mem_D, View.v, View.ρ, h] at hx
  simpa using hx.2 (by simpa)

lemma D_promote {a : ℕ} {R : Ref a} {m n : Mold} {c : View} {δ : ℝ}
    (fit : m.Fit R c δ) (r : n.Refines m)
    {x : V 4} (hx : x ∈ closure (n.D c 2 0)) (hn : c.coord x ≠ 0) :
    x ∈ m.D c 1 1 := by
  have sub : n.D c 2 0 ⊆ m.D c 0 0 := by
    rw [r.D_eq c le_rfl (show (-2 : ℝ) ≤ 0 by norm_num) 0]
    exact inter_subset_left
  exact fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (closure_mono sub hx) hn

namespace Panorama
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Album.Base] [Suit] [Plan]
  [Aperture.Data] [Exterior.Mount] [Exterior.Wrap.Data]
  [Fill.Rim] [Fill.Data] [Next.West]
  {e : Env} {p : Hy (Cue e)}
  (w : Panorama p)
include w
variable {y : V 4} {x : Hy (V 4)}

lemma fleet_core : (fleet e).Core (key e).zone := w.core.geometry

lemma central (hy : y ∈ (fleet e).vertices) (ht : y 0 ∈ Icc 0 (show0 e).P) :
    ∃ i, y = ((fleet e).node i).event := by
  obtain ⟨i, k, h⟩ := hy
  have d := h.symm ▸ (fleet e).event_mem i w.fleet_core.maxT_pos
  obtain rfl := w.framed.central_k ht d
  exact ⟨i, by simpa using h⟩

lemma cap_open (u : ℝ) : IsOpen ((rim e).cap u) :=
  isOpen_lt w.grown.built.smooth.continuous continuous_const

lemma cap_small (hy : y ∈ (rim e).cap 0) : rad (sp y) < 0.123 :=
  (w.grown.small y (le_of_lt (lt_trans hy (by norm_num)))).trans (by norm_num)

lemma halo_cap (hy : y ∈ (rim e).cap 0) (h : Near (𝓝 y) x) :
    Ev (x ∈ (rim e).cap 0) :=
  h.mem ((w.cap_open 0).mem_nhds hy)

lemma halo_chamber (hy : y ∈ (rim e).cap 0) (h : Near (𝓝 y) x) :
    Ev (sp x ∈ ki) :=
  (w.halo_cap hy h).mono fun t => (lt_trans (w.cap_small t) (by norm_num)).le

section WD
variable [MoldAPI]

lemma well_promote (hy : y ∈ closure (well e)) (hn : (show0 e).ref.view.coord y ≠ 0) :
    y ∈ (key e).zone := by
  obtain ⟨_, _, fit⟩ := w.plan.built.fit
  exact D_promote fit w.grown.refines hy hn

lemma pool_promote (h : Ev (x ∈ pool p)) :
    Ev (x ∈ Exterior.Wrap.D e (Exterior.board e) p) := by
  obtain ⟨_, _, fits⟩ := w.plan.built.fits
  filter_upwards [h, fits _ w.pose.reg.close] with _ hx fit
  exact D_promote fit w.grown.refines (subset_closure hx) (D_ne w.grown.built.rad_pos.le hx)

lemma pool_persists (h : Near (𝓝 y) x) :
    (y ∈ well e → Ev (x ∈ pool p)) ∧
    (Ev (x ∈ pool p) → y ∈ closure (well e)) := by
  have both := w.grown.built.persists (show |(2 : ℝ)| ≤ 2 by norm_num)
    (show |(0 : ℝ)| ≤ 2 by norm_num) w.pose.reg.close
    (x := y) (y := x) (k := 0) (by simpa [dist_eq_norm] using near_nhds_iff.mp h)
  exact ⟨both.1, fun h => both.2 (h.mono fun e => subset_closure e)⟩

lemma pool_open : Ev (IsOpen (pool p)) := by
  obtain ⟨_, _, fits⟩ := w.grown.built.fits
  exact (fits _ w.pose.reg.close).mono fun fit => (fit.roomy_D (by norm_num) (by norm_num)).isOpen

/-- Clearance on the lanes even after filling. Outside the overlap at a non-red seam we
cannot have an incoming focus or an outgoing spike. We state the contrapositive. -/
lemma cleared (cap : y ∈ (rim e).cap 0) (nonred : (show0 e).ref.view.coord y ≠ 0)
    (lane : y ∈ closure (fleet e).lanes) : y ∈ well e := by
  obtain ⟨_, _, fit⟩ := w.grown.built.fit
  have hu : |(0 : ℝ)| ≤ 2 := by norm_num
  have hw : |(-1 : ℝ)| ≤ 2 := by norm_num
  apply fit.nested hu hw (by norm_num) (by norm_num) _ nonred
  refine closure_mono ?_ ((w.cap_open _).inter_closure ⟨cap, lane⟩)
  have sm : (rim e).rad < ε e := w.grown.refines.rad.trans_lt w.plan.rad
  intro x hx
  exact (w.license.clearance w.grown.built sm hu hw
    ⟨subset_closure hx.2, hx.1⟩).resolve_right (w.away hx.2)

end WD

/-! ### Red geometry -/

def pin (e : Env) (t : ℝ) : V 3 := ((show0 e).ref.s t).X 0

def Red (e : Env) (x : Hy (V 4)) : Prop :=
  dist (sp x) (pin e (x 0)) ≺ 1

lemma pin_cont : Continuous (pin e) := by
  have al := w.grown.built.ok.aligned
  have cs : ContDiff ℝ 0 (show0 e).ref.s := contDiff_zero.mpr
    (continuous_iff_continuousAt.mpr (fun t => (al.hasDerivAt t).continuousAt))
  exact continuous_iff_continuousAt.mpr fun _ =>
    (Frame.Slot.cd_X cs.contDiffAt contDiffAt_const).continuousAt

lemma pin_eq : sp y = pin e (y 0) ↔ (show0 e).ref.view.coord y = 0 := by
  have ok := (w.grown.built.ok.aligned.good (y 0)).ok
  change sp y = _ ↔ ((show0 e).ref.s (y 0)).inv (sp y) = 0
  constructor
  · intro h; rw [h]; exact ok.inv_X _
  · intro h
    apply Eq.trans (ok.X_inv _).symm
    rw [h]; rfl

lemma red_near (hy : (show0 e).ref.view.coord y = 0) (h : Near (𝓝 y) x) :
    Red e x := by
  have t := (h.apply 0).map_nhds w.pin_cont.continuousAt
  apply near_zero_iff.mp
  simpa [w.pin_eq.mpr hy] using (h.map_nhds continuous_sp.continuousAt).dist t

lemma red_reduce (h : Red e x) :
    ∃ y, (show0 e).ref.view.coord y = 0 ∧ ∃ n : Hy ℤ,
      Near (𝓝 y) (x + (fleet e).step n) := by
  have per : Function.Periodic (pin e) (fleet e).P :=
    w.grown.built.ok.aligned.periodic.comp (fun s => s.X 0)
  have hh : Ev (∃ n : ℤ, x 0 + n • (fleet e).P ∈ Icc 0 (fleet e).P) := by
    apply Ev.of_forall
    intro
    obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico w.fleet_core.P_pos (x 0) 0).exists
    exact ⟨n, by simpa using Ico_subset_Icc_self hn⟩
  obtain ⟨n, hn⟩ := ev_exists.mp hh
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near hn
  refine ⟨tx t (pin e t), w.pin_eq.mp (by simp), n, ?_⟩
  have hp := (ht.map_nhds w.pin_cont.continuousAt).congr
    (Ev.of_forall ((per.zsmul n) (x 0)))
  have hs : Near (𝓝 (pin e t)) (sp x) := hp.trans_dist (by
    simp only [dist_comm (pin e _)]
    exact near_zero_iff.mpr h)
  have q := (ht.prodMk hs).map_nhds (continuousAt_fst.tx continuousAt_snd)
  apply q.congr
  apply Ev.of_forall
  intro
  simpa [Fleet.step] using tx_add (x 0) (n • (fleet e).P) (sp x) 0

lemma clear_tip (hy : (show0 e).ref.view.coord y = 0) : y ∈ (fleet e).clear := by
  intro i k h
  have d := w.fleet_core.diamond_closure i w.fleet_core.six_lt_maxT le_rfl h
  have z := w.fleet_core.perD (w.fleet_core.diamond i d) k
  rw [sub_add_cancel] at z
  exact D_ne w.plan.built.rad_pos.le z hy

lemma red_clear (h : Red e x) : Ev (x ∈ (fleet e).clear) := by
  obtain ⟨y, hy, n, s⟩ := w.red_reduce h
  exact (s.open w.fleet_core.clear_open (w.clear_tip hy)).mono
    fun q => ((fleet e).add_step_mem_clear _ _).mp q

lemma cap_tip (hy : (show0 e).ref.view.coord y = 0) : y ∈ (rim e).cap (-1) := by
  suffices (rim e).f y < -2 by exact this.trans (by norm_num)
  have g := w.grown.built
  have z : 0 ≤ (rim e).Z := by
    unfold Mold.Z
    rarith [g.lo, g.hi]
  have r : 0 ≤ (rim e).R := g.core_valid.R_pos.le
  refine (g.box_fits y ?_).2
  rw [hy]
  simpa [Mold.box] using And.intro (mul_nonneg r z) r

lemma red_cap (h : Red e x) : Ev (x ∈ (rim e).cap (-1)) := by
  obtain ⟨y, hy, n, s⟩ := w.red_reduce h
  refine (s.open (w.cap_open _) (w.cap_tip hy)).mono fun q => ?_
  have eq : (fleet e).step n = n • tx (fleet e).P 0 := by
    simpa only [Fleet.step, smul_zero, Int.cast_smul_eq_zsmul] using tx_smul (fleet e).P (0 : V 3) n
  change (rim e).f x < -1
  rw [← (w.grown.built.periodic.zsmul n) x]
  exact eq ▸ q

lemma red_inside (h : Red e x) : Ev (x ∈ (rim e).cap 0) :=
  (w.red_cap h).mono fun q => lt_trans q (by norm_num : (-1 : ℝ) < 0)

lemma red_chamber (h : Red e x) : Ev (sp x ∈ ki) :=
  (w.red_inside h).mono fun q => (lt_trans (w.cap_small q) (by norm_num)).le

end Panorama

section JetZoom

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem iso_jet [CompleteSpace E] {b : Budget} {k : ℕ} {u : Hy (Ground E)} {A : Hy ℝ}
    (h : u ≲g[b, Ground.Iso (k + 1) univ] A) (x : Hy (V 4)) :
    JetAt b k A u.uncurry x := by
  obtain ⟨_, h, r⟩ := h
  refine .of_bound r (h.mono fun h => ?_)
  exact ⟨(Ground.Iso_class h isOpen_univ).at (mem_univ _),
    Ground.Iso_jnorm h isOpen_univ (mem_univ _)⟩

lemma jet_pull1 {b : Budget} {f : Hy (E → F)} (L : Hy (G →L[ℝ] E)) (x : Hy G)
    {A B : Hy ℝ} (h : JetAt b 1 A f (L x)) (le : max 1 ‖L‖ * A ≲[b] B) :
    JetAt b 1 B (fun y => f (L y)) x := by
  refine .of_bound ?_ (h.cd.mono fun hf =>
    ⟨hf.comp x L.contDiff.contDiffAt, jnorm_comp_clm L hf⟩)
  simp only [pow_one]
  ugrow [le, h.bound]

lemma jet_slice1 {b : Budget} {f : Hy (E × G → F)} {x : Hy E} {y : Hy G} {A : Hy ℝ}
    (h : JetAt b 1 A f (x, y)) : JetAt b 1 A (fun z => f (x, z)) y := by
  let L := ContinuousLinearMap.inr ℝ E G
  have g := jet_pull1 L y (A := A) (B := A) (JetAt.comp_add_left (f := f) (x, 0)
    (by simpa [L] using h)) (by ugrow [])
  simpa [L] using g

lemma jet_unzoom1 {W : Scale} {f : Hy (E → F)} {x : Hy E} {A : Hy ℝ}
    (h : JetAt W.sub 1 (W.K⁻¹ * A) (fun z => f (x + W.K⁻¹ • z)) 0) :
    JetAt W.sub 1 A f x := by
  let L : Hy (E →L[ℝ] E) := W.K • ContinuousLinearMap.id ℝ E
  have q := jet_pull1 L 0 (h.congr_point (.of_forall (by simp))) (B := A) (by
    have le : Ev (max 1 ‖L‖ ≤ 1 + |W.K|) := by
      apply Ev.of_forall
      intro
      apply max_le (le_add_of_nonneg_right (abs_nonneg _))
      unfold L; rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (le_add_of_nonneg_left zero_le_one)
    have pos : Ev (0 ≤ max 1 ‖L‖) := .of_forall (le_sup_of_le_left zero_le_one)
    ugrow [W.K_sub, le, pos])
  have t := JetAt.comp_add_left (-x) (x := x)
    (q.congr_point (.of_forall (by simp)))
  apply t.congr
  filter_upwards [W.K_pos] with _ hk
  simp [L, inv_smul_smul₀ hk.ne']

end JetZoom

namespace Panorama

variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Album.Base] [Suit] [Plan]
  [Aperture.Data] [Exterior.Mount] [Exterior.Wrap.Data]
  [Fill.Rim] [Fill.Data] [Next.West]
  {e : Env} {p : Hy (Cue e)}
  (w : Panorama p)
include w
variable {y : V 4} {x : Hy (V 4)}

lemma pair : LoopPair pulse (show0 e).P (show0 e).u (west p) :=
  ⟨gyro_base w.on, gyro_round w.good.round w.on w.hp⟩

lemma guide_est (x : Hy (V 4)) :
    JetAt pulse.sub 2 pulse.a ((guide p).uncurry - (show0 e).u.uncurry) x := by
  let v : Hy SkyField := (Album.Base.beam e p).band.u
  have eq : Ev (guide p = (show0 e).u + pulse.σ • v) := .of_forall (by
    simp [guide, Album.guide, v, w.zero])
  have ord : 2 + 1 ≤ e.θ.S / 4 := by upar at w.on.valid.tower
  have jet : JetAt pulse.sub 2 1 v.uncurry x :=
    (iso_jet (iso_reduce w.tone.field ord) x).mono_budget (Budget.base_le _)
  have sm : pulse.σ ≲[pulse.sub] pulse.a := by ugrow [pulse.σ_sub, pulse.a_sub]
  apply (jet.const_smul sm).mono (by ugrow []) |>.congr
  filter_upwards [eq] with _ g
  rw [g]
  exact Eventually.of_forall fun z => by simp [Ground.uncurry]

lemma west_germ (hx : Ev (x ∈ (rim e).cap 0)) :
    Ev ((west p).uncurry =ᶠ[𝓝 x] (fill p).uncurry) :=
  ((w.good.echo.fn _ w.hp).and hx).mono fun q =>
    mem_of_superset ((w.cap_open _).mem_nhds q.2) (fun _ h => q.1.u h)

lemma aper_germ [MoldAPI] (hx : Ev (x ∈ (rim e).cap 0)) (hp : Ev (x ∈ pool p)) :
    Ev ((west p).uncurry =ᶠ[𝓝 x] (aper p).uncurry) := by
  filter_upwards [w.west_germ hx, hp, w.pool_open, (w.grown.extension _ (widens w.hp)).same]
    with _ h hp op agr
  exact h.trans (mem_of_superset (op.mem_nhds hp) (fun _ h => agr.u h))

lemma aper_env :
    Ev ((show0 e).scene.env (west p) = (show0 e).scene.env (aper p)) := by
  filter_upwards [w.good.echo.env _ w.hp, (w.grown.extension _ (widens w.hp)).env]
    with _ h g using h.trans g

lemma aper_bulb [MoldAPI] (hx : Ev (x ∈ (rim e).cap 0)) (hp : Ev (x ∈ pool p)) :
    Ev (bulb (show0 e).scene (west p) x = bulb (show0 e).scene (aper p) x) :=
  ((w.aper_germ hx hp).and w.aper_env).mono fun q => bulb_congr q.1 (by rw [q.2])

lemma leading (hx : Ev (x ∈ (rim e).cap 0)) (hp : Ev (x ∉ pool p)) :
    Thin pulse.sub (j2 (west p).uncurry x) (j2 (show0 e).u.uncurry x) := by
  have lead := (w.grown.extension _ (widens w.hp)).leading x
    ((hx.and hp).mono fun q => ⟨lt_trans q.1 (by norm_num : (0 : ℝ) < 2), q.2⟩)
  have j : JetAt pulse.sub (e.θ.S / 20) pulse.a
      ((fill p).uncurry - (guide p).uncurry) x := by
    refine ⟨lead.cd, ?_⟩
    change jnorm _ (fill p - guide p).uncurry x ≲[pulse.sub] pulse.a
    have t : jnorm (e.θ.S / 20) (fill p - guide p).uncurry x ≺ pulse.σ := lead.tiny
    ugrow [t, pulse.σ_sub, pulse.a_sub]
  apply thin_j2 _ _ pulse.a_sub
  · exact .of_forall w.pair.base.base.cd.contDiffAt
  · apply ((j.of_le _).add (w.guide_est x)).congr
    · exact (w.west_germ hx).mono fun h => h.mono fun z e => by simp [e]
    · exact .of_forall (by intro; upar at w.on.valid.tower)

/-- Through red, using the Wrapped aperture estimates. -/
lemma wrapped [MoldAPI] (cap : Ev (x ∈ (rim e).cap 0))
    (wd : Ev (x ∈ pool p)) (clear : Ev (x ∈ (fleet e).clear)) :
    Thin pulse.sub (j1 (west p).uncurry x) (j1 (show0 e).u.uncurry x) := by
  have g := w.pose.general x ((w.pool_promote wd).and clear)
  have hi : 1 ≤ e.θ.S / 2 := by upar at w.on.valid.tower
  let r : Hy Next.Rep := Exterior.Wrap.rep e p
  have slow : JetAt pulse.sub 1 pulse.a (r.g - (guide p).uncurry) x := by
    have j := JetAt.mk (b := pulse.sub) (A := pulse.a) g.slow.1
      (by ugrow [g.slow.2, pulse.σ_sub, pulse.a_sub])
    exact jet_slice1 (j.of_le (.of_forall hi))
  have fast : JetAt pulse.sub 1 pulse.a (Exterior.Wrap.fast e p) x :=
    jet_unzoom1 (g.fast_zoom.of_le (.of_forall (by intro; decide)))
  have err : JetAt pulse.sub 1 pulse.a ((aper p).uncurry - r.eval pulse.K) x := by
    have j := JetAt.mk (b := pulse.sub) (A := pulse.a) g.eval.1
      (by ugrow [g.eval.2, pulse.a_poly, pulse.sub_le])
    exact jet_slice1 (j.of_le (.of_forall hi))
  apply thin_j1 _ _ pulse.a_sub
  · exact .of_forall ((w.pair.base.base.cd.of_le (by decide)).contDiffAt)
  · refine (((err.add fast).add slow).add
      ((w.guide_est x).of_le (.of_forall (by intro; decide)))).congr ?_
    refine (w.aper_germ cap wd).mono fun h => h.mono fun z e => ?_
    change _ - _ = _ - (r.g z + Exterior.Wrap.fast _ _ z) + _ + _ + _
    simp [Pi.sub_apply, e, ← sub_sub]

lemma red_thin [MoldAPI] (h : Red e x) :
    Thin pulse.sub (j1 (west p).uncurry x) (j1 (show0 e).u.uncurry x) := by
  have cap := w.red_inside h
  by_cases hp : Ev (x ∈ pool p)
  · exact w.wrapped cap hp (w.red_clear h)
  · exact (w.leading cap (ev_not.mpr hp)).fst

lemma finite_two
    (h : Thin pulse.sub (j2 (west p).uncurry x) (j2 (show0 e).u.uncurry x)) :
    ‖j2 (west p).uncurry x‖ ≲ 1 := by
  have le : 3 ≤ e.θ.sound := le_trans (by decide) (reach_sound w.on.valid)
  obtain ⟨r, b⟩ := w.on.sound
  have bd : Ev (‖j2 (show0 e).u.uncurry x‖ ≤ r) := .of_forall
    ((norm_j2 (k := 2) w.pair.base.base.cd.contDiffAt le_rfl).trans
      (Ground.Iso_jnorm (Ground.Iso_of_le b le) isOpen_univ (mem_univ _)))
  have tri : Ev (‖j2 (west p).uncurry x‖ ≤
      ‖j2 (west p).uncurry x - j2 (show0 e).u.uncurry x‖ + ‖j2 (show0 e).u.uncurry x‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  ugrow [tri, bd, h.small]

lemma finite_one
    (h : Thin pulse.sub (j1 (west p).uncurry x) (j1 (show0 e).u.uncurry x)) :
    ‖j1 (west p).uncurry x‖ ≲ 1 := by
  obtain ⟨j, near⟩ := w.pair.base.base.jet x
  rw [Ground.uncurry_j1] at near
  obtain ⟨c, hc, q⟩ := (h.near near).bounded
  exact ⟨c, hc, q.mono fun e => by simpa using e.le⟩

lemma finite_aper_env (hx : ∃ g, Spot (show0 e).scene (west p) x g) :
    ‖((show0 e).scene.env (aper p)).uncurry x‖ ≲ 1 := by
  obtain ⟨_, q⟩ := hx
  obtain ⟨c, hc, t⟩ := q.env
  refine ⟨c, hc, ?_⟩
  filter_upwards [w.aper_env, t] with _ h t
  rwa [← h]

end Panorama

/-! ## The stack of lenses

Two different calls to the patch conclusions are important to achieve correct staging.

* The value/gradient estimates are direct.
* The potential estimate uses them again (via the hypothesis `Strobe`, which
  on the assembled field follows from `Rise.spot`). Additionally, it uses
  the deeper `Phase` results – thus e.g. the red `Glass`, keyed to the operator
  exhibiting those very estimates. We package the conclusion with these as
  extra assumptions, to parallelize the casework.
-/

section Lenses
variable [Base] [Keys] [Next.West] {e : Env}

abbrev lens (p : Hy (Cue e)) : Hy (Phase.Coeff SymIx) :=
  bulb (show0 e).scene (west p)

def Strobe (p : Hy (Cue e)) (y : V 4) : Prop :=
  ∀ x : Hy (V 4), Near (𝓝 y) x → Ev (x ∈ westZone) →
    Spot (show0 e).scene (west p) x ((show0 e).u.uncurry y)

def Green (p : Hy (Cue e)) : Prop :=
  ∃ z : Hy (Phase.Glass SymIx), ∀ x : Hy (V 4),
    Panorama.Red e x → Phase.Lit pulse (lens p) z x

variable [Layout]

structure Sight (p : Hy (Cue e)) (y : V 4) : Prop where
  rough : Clear pulse y westZone (show0 e).u (west p) ∨ (
    y ∈ (fleet e).vertices ∧ y ∉ (show0 e).setup.locus ∧
    rad (sp y) < 0.123 ∧ Burst pulse y westZone (show0 e).u (west p))
  giant [Phase.Theory] [Phase.RegularAPI] [Next.ChamberAPI] :
    Green p → Strobe p y →
    Giant.Local pulse y westZone (Reduced.psym ((show0 e).u.uncurry y)) (lens p)

end Lenses

namespace Panorama

variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Album.Base] [Suit] [Plan]
  [Aperture.Data] [Exterior.Mount] [Exterior.Wrap.Data]
  [Fill.Rim] [Fill.Data] [Next.West]
  {e : Env} {p : Hy (Cue e)}
  (w : Panorama p)
include w
variable {y : V 4}

lemma halo_zone (hc : y ∈ (rim e).cap 0) {x : Hy (V 4)} (hx : Near (𝓝 y) x) :
    Ev (x ∈ westZone) :=
  (w.halo_cap hc hx).mono fun q => (w.cap_small q).trans (by norm_num)

lemma quiet
    (h : ∀ x : Hy (V 4), Near (𝓝 y) x →
      Thin pulse.sub (j2 (west p).uncurry x) (j2 (show0 e).u.uncurry x)) :
    Sight p y where
  rough := .inl fun x hx _ => (h x hx).fst
  giant _ s := .inl fun x hx hD => (s x hx hD).bounded (w.finite_two (h x hx))

lemma red [MoldAPI] (h : (show0 e).ref.view.coord y = 0) : Sight p y where
  rough := .inl fun _ hx _ => w.red_thin (w.red_near h hx)
  giant g s := by
    obtain ⟨z, hz⟩ := g
    exact local_of_lit (fun x hx => hz x (w.red_near h hx))
      (fun _ _ _ => .of_forall rfl) (fun x hx hD => (s x hx hD).near)

section Inner
variable [MoldAPI] [Aperture.After]

/-- Non-node inner cap. In the non-spine case we can even afford
a seam in the halo; on the spine we invoke clearance. -/
lemma inner (cap : y ∈ (rim e).cap 0)
    (nonred : (show0 e).ref.view.coord y ≠ 0) (nv : y ∉ (fleet e).vertices) :
    Sight p y := by
  by_cases wd : y ∈ closure (well e)
  case neg =>
    refine w.quiet fun x hx => w.leading (w.halo_cap cap hx) ?_
    exact ev_not.mpr fun q => wd ((w.pool_persists hx).2 q)
  have zone := w.well_promote wd nonred
  obtain ⟨r, f⟩ := Aperture.far w.he (widens w.hp) zone nv
  have far := f.self_of_nhds
  by_cases spine : y ∈ Far.spine (key e)
  case neg =>
    apply w.quiet
    intro x hx
    by_cases hp : Ev (x ∈ pool p)
    · have he := (w.aper_germ (w.halo_cap cap hx) hp).mono fun g => j2_congr g
      have q := far_two w.core zone far hx spine
      exact (Thin.of_eq he).trans q
    exact w.leading (w.halo_cap cap hx) (ev_not.mpr hp)
  have inside := w.cleared cap nonred (subset_closure spine.1)
  have clear (x : Hy (V 4)) (hx : Near (𝓝 y) x) :
      Thin pulse.sub (j1 (west p).uncurry x) (j1 (show0 e).u.uncurry x) := by
    have he := w.aper_germ (w.halo_cap cap hx) ((w.pool_persists hx).1 inside)
    have q := far_one w.core zone far hx
    have g := he.mono fun e => j1_congr e
    exact (Thin.of_eq g).trans q
  refine ⟨.inl fun x hx _ => clear x hx, ?_⟩
  intro _ _ _ _ s
  have param (x : Hy (V 4)) (hx : Near (𝓝 y) x) :=
    w.finite_aper_env ⟨_, s x hx (w.halo_zone cap hx)⟩
  have base (x : Hy (V 4)) (hx : Near (𝓝 y) x) :=
    (s x hx (w.halo_zone cap hx)).substrate (w.finite_one (clear x hx))
  have eqn (x : Hy (V 4)) (hx : Near (𝓝 y) x) :=
    (w.aper_bulb (w.halo_cap cap hx) ((w.pool_persists hx).1 inside)).mono fun h =>
      h.trans (bulb_eq ..)
  obtain ⟨z, hz⟩ := Phase.RegularAPI.light w.core zone spine far param eqn base
  exact local_of_lit hz (fun _ _ _ => .of_forall rfl) (fun x hx hD => (s x hx hD).near)

end Inner

section Node
variable [Aperture.After] [Focus.Theory]

lemma aperture_node [Reduced.ReducedAPI] (i : Fin (Base.count e)) :
    let y := ((fleet e).node i).event
    Burst pulse y univ (show0 e).u (aper p) ∧
    Parametrix pulse y (bulb (show0 e).scene (aper p)) := by
  let c := (key e).context i
  have eq : c.node = ((fleet e).node i).event := (key e).context_node i
  have ok := w.core.context_ok i
  have packet := Aperture.packet w.he (widens w.hp) i
  have test := Aperture.test w.he (widens w.hp) i
  rw [← eq]
  constructor
  · refine burst_focus ok rfl ?_ packet
    have inside : c.node ∈ (key e).zone := by
      rw [eq]
      exact w.fleet_core.diamond i ((fleet e).event_mem i w.fleet_core.maxT_pos)
    exact (w.fleet_core.openD.eventually_mem inside).mono fun _ hx =>
      ⟨rfl, (w.core.base_good hx).goodA.2⟩
  · have h := Focus.Theory.parametrix ok packet test
    suffices eqn : @Eq (Hy (Phase.Coeff SymIx)) (bulb (show0 e).scene (aper p))
        (c.lin (Aperture.settings e p) (Aperture.wave e p)) by
      rw [eqn]
      exact h
    funext j x
    unfold Focus.Context.lin
    rw [bulb_eq, show c.F = Reduced.qform from rfl, Reduced.qform_one]
    rfl

lemma node [MoldAPI] [Reduced.ReducedAPI]
    (cap : y ∈ (rim e).cap 0) (nonred : (show0 e).ref.view.coord y ≠ 0)
    (ht : y 0 ∈ Icc 0 (show0 e).P) (hv : y ∈ (fleet e).vertices) :
    Sight p y := by
  have inside := w.cleared cap nonred (vertex_lane w.fleet_core.toGeometry hv)
  obtain ⟨i, hi⟩ := w.central hv ht
  have hit : y ∈ (fleet e).collision := by
    rw [hi]
    exact Fleet.mem_collision ((fleet e).event_mem i w.fleet_core.maxT_pos)
  obtain ⟨burst, para⟩ := w.aperture_node i
  rw [← hi] at burst para
  constructor
  · refine .inr ⟨hv, disjoint_left.mp w.locus (subset_closure hit),
      w.cap_small cap, burst.transfer (fun x hx _ => ⟨.of_forall (mem_univ _), ?_⟩)⟩
    have e := w.aper_germ (w.halo_cap cap hx) ((w.pool_persists hx).1 inside)
    exact Thin.of_eq (e.mono fun g => j1_congr g)
  · intro _ _ _ _ s
    exact local_of_param para
      (fun _ hx => (w.aper_bulb (w.halo_cap cap hx) ((w.pool_persists hx).1 inside)).mono
        fun h => h.symm)
      (fun x hx => s x hx (w.halo_zone cap hx))

end Node

end Panorama

lemma thin_haze {zone : Set (V 4)} {n : ℕ} {u : Hy SkyField} {u₀ : SkyField}
    (h : Next.Haze zone n (u - u₀).uncurry)
    (h₀ : ContDiff ℝ 2 u₀.uncurry)
    {x : Hy (V 4)} (hx : Ev (x ∈ zone)) :
    Thin pulse.sub (j1 u.uncurry x) (j1 u₀.uncurry x) :=
  thin_j1 (.of_forall ((h₀.of_le (by decide)).contDiffAt)) ⟨(h.one x hx).1, .refl _⟩
    (h.one x hx).2

namespace Panorama

variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Album.Base] [Suit] [Plan]
  [Aperture.Data] [Exterior.Mount] [Exterior.Wrap.Data]
  [Fill.Rim] [Fill.Data] [Next.West]
  {e : Env} {p : Hy (Cue e)}
  (w : Panorama p)
include w

lemma outer {y : V 4} (hy : sp y ∈ ki) (hf : 0 ≤ (rim e).f y) :
    Sight p y := by
  have zone {x : Hy (V 4)} (hx : Near (𝓝 y) x) (hd : Ev (x ∈ westZone)) :
      Ev (x ∈ Next.West.zone (rim e)) :=
    hd.and ((Near.const _).ev_lt (hx.map_nhds w.grown.built.smooth.continuous.continuousAt)
      (lt_of_lt_of_le (by norm_num) hf))
  constructor
  · refine .inl fun x hx hd => ?_
    have h : Next.Haze _ _ (west p - (show0 e).u).uncurry := w.good.scope.haze p w.hp
    exact thin_haze h w.pair.base.base.cd (zone hx hd)
  · intro _ _ _ _ s
    obtain ⟨d, q, b, firm, rate, r, -, ht, -, lamp⟩ := w.good.beacon
    obtain ⟨u, forecast, portal, eqn⟩ := lamp p w.hp
    obtain ⟨z, age, cr⟩ := Next.ChamberAPI.crystal firm forecast portal
    have lit (x : Hy (V 4)) (hx : Near (𝓝 y) x) :
        Phase.Lit pulse (d.lc d.ξ u).uncurry z x := by
      apply cr.lit rate
      have cont : Continuous d.h := by simpa using firm.height.cd.continuous
      have rh : Continuous Phase.outer := continuous_rad.comp continuous_sp
      have lt : -1 < d.h y := by rw [ht y hy]; rarith [hf]
      have a := (hx.map_nhds rh.continuousAt).ev_lt (.const _) (lt_of_le_of_lt hy r)
      have b := (Near.const _).ev_lt (hx.map_nhds cont.continuousAt) lt
      exact (a.and b).mono fun q => ⟨q.1.le, q.2.le⟩
    exact local_of_lit lit
      (fun x hx hd => (eqn.and (zone hx hd)).mono fun e => (e.1 e.2).symm)
      (fun x hx hd => (s x hx hd).near)

variable [Wedge.MoldAPI] [Reduced.ReducedAPI] [Aperture.After] [Focus.Theory]

theorem sight (y) (hy : y ∈ txProd (Icc 0 (show0 e).P) ki) : Sight p y := by
  rcases lt_or_ge ((rim e).f y) 0 with cap | cap
  · by_cases h : (show0 e).ref.view.coord y = 0
    · exact w.red h
    by_cases g : y ∈ (fleet e).vertices
    · exact w.node cap h hy.1 g
    exact w.inner cap h g
  exact w.outer hy.2 cap

theorem wake : Wakes e (west p) :=
  ⟨w.pair, fun y hy => (w.sight y hy).rough⟩

variable [ClipAPI] [Wiring.API]

theorem sunny [Phase.Theory] [Phase.RegularAPI] [Next.ChamberAPI]
    (g : Green p) : LitWest e (west p) where
  fresh := w.wake.fresh
  local_at y hy := by
    have s : Strobe p y := fun _ hx hd =>
      (w.wake.rise_on w.on).spot hx (hd.mono fun h => innerI_sub h)
    have loc := (w.sight y hy).giant g s
    unfold lens at loc
    rw [w.on.shrink] at loc
    exact loc

end Panorama

class Atlas [Base] [Layout] [Keys] [Requested] [Next.West] : Prop where
  wakes {e : Env} (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4)) :
    Wakes e (west p)
  sunny [Phase.Theory] [Phase.RegularAPI] [Next.ChamberAPI]
      {e : Env} (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4))
      (g : Green p) : LitWest e (west p)

section
variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Album.Base] [Suit] [Plan]
  [Aperture.Data] [Exterior.Mount] [Exterior.Wrap.Data]
  [Fill.Rim] [Fill.Data] [Next.West]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI]
  [Optics.Threats] [Basic] [Wedges] [World] [Plan.API]
  [Fill.Aux] [Fill.API] [Exterior.Wrap.API] [Next.West.API]
  [Album.Media] [GlobalK.TableAPI]
  [Wedge.MoldAPI] [Reduced.ReducedAPI] [Aperture.After] [Focus.Theory]
  [ClipAPI] [Wiring.API]

theorem atlas : Atlas where
  wakes he _ hp := (panorama he hp).wake
  sunny he _ hp := (panorama he hp).sunny

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.atlas

/-- Feeding the rough inputs back to phase analysis specifically at the red ray. -/
theorem redCert : Phase.RedCert where
  check {e} he {p} hp {x} hx := by
    have w := panorama he hp
    have red : Panorama.Red e x := hx
    have cap := w.red_inside red
    have wd : Ev (x ∈ (rim e).D (Aperture.view e p) (-1) 0 ↔ x ∈ pool p) := by
      filter_upwards [w.red_cap red] with _ h
      exact ⟨fun g => ⟨lt_trans h (by norm_num : (-1 : ℝ) < 2), g.2⟩, fun g => ⟨h, g.2⟩⟩
    have hs := (w.wake.rise_on w.on).someSpot (w.red_chamber red)
    obtain ⟨g, s⟩ := hs
    refine ⟨s.substrate (w.finite_one (w.red_thin red)), fun hin =>
      ⟨w.finite_aper_env ⟨g, s⟩, w.aper_bulb cap
        ((wd.and hin).mono fun q => q.1.mp q.2)⟩, fun hout =>
      s.bounded (w.finite_two (w.leading cap
        ((wd.and hout).mono fun q => q.1.not.mp q.2)))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.redCert

end

section
variable [Base] [Layout] [Keys] [Requested] [Next.West] [Cusp.Engine]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI] [Atlas]

theorem sunrise : Sunrise where
  west he _ hp := (Atlas.wakes he hp).early (on he)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.sunrise

end

section

variable [Base] [Layout] {e : Env}

abbrev Noon (e : Env) := WakeFullI pulse (show0 e).P (show0 e).setup
  (fleet e).vertices (show0 e).u

variable [Cusp.Engine] {u : Hy SkyField}

lemma Noon.light (w : Noon e u) (h : (show0 e).On) :
    Light pulse (show0 e).P ki (show0 e).scene (show0 e).u u (show0 e).scene.xi := by
  rw [h.shrink]
  exact WakeFullI.light w h.studio.setup h.studio.good

lemma Noon.sunlit (w : Noon e u) (h : (show0 e).On) :
    Sunlit e u where
  toEarly := Wakes.early w.toWakeI h
  raw := w.dawn.zero
  lite := by
    obtain ⟨U, le, hu⟩ := (Noon.light w h).lite
    exact hu.mono (openI.preimage continuous_sp) (fun _ hx => le (innerI_sub hx))
  one z hz hn := by
    apply w.dawn.one
    refine w.dawn.central z ?_ ?_
    · rw [cube, Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_rad _).trans (hz.le.trans (by norm_num))
    · rintro n ⟨⟨i,k,H⟩, _⟩
      apply hn
      refine ⟨i,n+k,?_⟩
      rw [← H, Fleet.step_add, ← sub_sub]
      rw [zsmul_eq_mul]
      rfl

end

abbrev piano [Keys] [Piano] {e : Env} (p : Hy (Cue e)) : Hy SkyField := ((Piano.arc e).fn p).u
abbrev fixed [Keys] [FixM] {e : Env} (p : Hy (Cue e)) : Hy SkyField := ((FixM.arc e).fn p).u

lemma piano_west [Base] [Keys] [Cusp.Engine] [Album.Base] [Next.West] [Piano]
    {e : Env} (g : Piano.Good e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4)) :
    Ev (∀ t x, x ∈ ki → piano p t x = west p t x) :=
  (g.fn p hp).mono fun h t x hx => by
    have := h.u (x := tx t x) (by simpa using hx)
    simpa using this

/-- Strengthens `Morning` with the global first-jet behavior of the wake (including
at vertices). -/
class Matins [Base] [Layout] [Keys] [Requested] [Piano] : Prop where
  noon {e : Env} (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4)) :
    Noon e (piano p)

section
variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI] [Piano]

theorem matins [Album.Base] [Next.West] [Atlas] [Piano.API] [PanelAPI]
    [Ground.RegAPI] [Micro.ParaExtraAPI] [Micro.ParaPhysAPI] : Matins where
  noon he p hp := by
    have h := on he
    have m := Piano.good he
    exact ((Atlas.wakes he hp).change (gyro_round m.house.toRound h hp)
      (piano_west m hp)).full PanelAPI.forBall (fun t => (h.fits t trivial).1.1)
      ((m.house.fits p hp).mono fun f t => (f t trivial).1.1)

theorem morning [Matins] : Morning where
  piano he _ hp := (Matins.noon he hp).sunlit (on he)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.matins Stabilization.Branching.Stab.Laser.Solar.morning

end

class Vespers [Base] [Layout] [Keys] [Requested] [FixM] : Prop where
  noon {e : Env} (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 4.5)) :
    Noon e (fixed p)

section
variable [Base] [Layout] [Keys] [Requested] [Cusp.Engine]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI] [FixM]

theorem vespers [Album.Base] [Piano] [CutD] [Matins] [FixM.API] : Vespers where
  noon {e} he p hp := by
    have p5 : Ev (‖p‖ < 5) := hp.mono (fun h => h.trans (by norm_num))
    have hp' : Ev (‖(CutD.tilt e).fn p‖ < 5.4) :=
      ((FixM.API.tilt he).lt p p5).mono (fun h => h.trans (by norm_num))
    have f := FixM.fixed he
    have hw := Matins.noon he hp'
    have hf := f.on p hp
    refine hw.dimmed (hw.actual.dimmed (hf.mono (fun h => h.periodic.u)) (hf.mono
      (fun h => h.per)) (iso_reduce (f.base p hp).small ?_))
    unfold reachOrder Turf.sound
    upar at (on he).valid.tower

theorem evening [Vespers] : Evening where
  fixed he _ hp := (Vespers.noon he hp).sunlit (on he)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.vespers Stabilization.Branching.Stab.Laser.Solar.evening

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
