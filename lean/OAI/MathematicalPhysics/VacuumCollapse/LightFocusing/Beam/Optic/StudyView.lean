module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Shoots
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.March
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Comparing rays: setup and shared tools

* Intermediate milestones in the proof of `AgreesAPI`. For each API
  below we give a provider (possibly depending on earlier APIs and on
  `CurvatureAPI`).
* Local laboratories: panel assumptions, cumulative estimates on
  local trajectories, corrected Jacobi system.
* Panel view of a comparison with a standard reference ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-! ## Intermediate milestones -/

section Study

/-! ### Local assumptions and force identification -/

section
variable [Freq]

/-- Local laboratory. Like a Scene with a Corrector. Vacuum
not required (so also applicable to a constant family). -/
structure Ready (U : Set (V 3)) (g : G) (a : Hy G) (S : Hy (State → Screen)) : Prop where
  op : IsOpen U
  reg : Regular U g
  smooth : Ev (Regular U a)
  close {x : Hy X} : Halo U x → ‖a x - g x‖ ≺ₛ 1
  correct : Corrector U g a S

/-- The data for a local comparison. -/
structure Lab where
  U : Set (V 3)
  g : G
  a : Hy G
  S : Hy (State → Screen)
  ready : Ready U g a S

abbrev Lab.T (L : Lab) : State → Screen := tidal L.g
abbrev Lab.F (L : Lab) : Hy (State → Screen) := force L.a L.S

/-- Effective curvature identification on all the short steps. -/
def Lab.Identified (L : Lab) : Prop :=
  ∀ {d : Hy ℝ} {z : Hy (ℝ → State)}, Step L.U L.a d z →
    ‖avg (L.F ∘ z) - L.T (z 0)‖ ≺ₛ 1

/-! ### Global assumptions and ray tracking -/

/-- The data for a comparison on the whole slab, using labs in each panel. -/
structure World (Y : Mfd 3) [Pack Y] where
  g : MetricField Y
  a : Hy (MetricField Y)
  S (i : Disk Y) : Hy (State → Screen)
  background : OnStage g
  actual : Ev (OnStage a)
  ready (i : Disk Y) : Ready (precinct i) (formula g i) (formula a i) (S i)

variable {Y : Mfd 3} [Pack Y]

def World.lab (W : World Y) (i : Disk Y) : Lab :=
  ⟨_, _, _, _, W.ready i⟩

def World.Vacuum (W : World Y) : Prop :=
  ∀ i : Disk Y, Ev (∀ x ∈ plank (precinct i), Coord.ricci (formula W.a i) x = 0)

/-- Near, in each panel containing x. -/
def Looks (x : StateOn Y) (y : Hy (StateOn Y)) : Prop :=
  ∀ ⦃i : Disk Y⦄, Inside i x → Ev (Inside i y) ∧ Near (𝓝 (see i x)) (see i y)

/-- Trial trajectory v, standard reference trajectory u. -/
structure Study (W : World Y) where
  x : StateOn Y
  u : Pencil Y
  refRay : Shoots W.g x u
  y : Hy (StateOn Y)
  v : Hy (Pencil Y)
  test : Ev (Shoots W.a y v)
  launch : Looks x y

/-- The slice time t has standard part p; both active (in the band). -/
structure When (p : ℝ) (t : Hy ℝ) : Prop where
  mem : p ∈ band
  active : Ev (t ∈ band)
  near : Near (𝓝 p) t

namespace Study

variable {W : World Y} (R : Study W)

/-- State and affine clock convergence. -/
structure Tracks : Prop where
  state {p} {t : Hy ℝ} : When p t → Looks (R.u.r p) (R.v.r t)
  clock {p} {t : Hy ℝ} : When p t → Near (𝓝 (R.u.affine p)) (R.v.affine t)

/-- The panel sees the reference point and has local estimates there. -/
structure Visible (i : Disk Y) (p : ℝ) : Prop where
  inside : Inside i (R.u.r p)
  spatial : sp (see i (R.u.r p)).1 ∈ precinct i

/-- Corrector evaluated on the trajectory. -/
def coef (i : Disk Y) : Hy (ℝ → Screen) :=
  W.S i ∘ see i ∘ R.v.r

/-- Corrected momentum. -/
def mom (i : Disk Y) : Hy (ℝ → Screen) :=
  fun t => R.v.P t + R.coef i t * R.v.D t

/-- Jacobi convergence. -/
structure Follows : Prop where
  D {p} {t : Hy ℝ} : When p t → Near (𝓝 (R.u.D p)) (R.v.D t)
  P {i p} {t : Hy ℝ} : R.Visible i p → When p t → Near (𝓝 (R.u.P p)) (R.mom i t)

/-- Persistence of the count, through error in endpoints. -/
def Counts : Prop :=
  ∀ ⦃p q⦄ ⦃s t : Hy ℝ⦄, When p s → When q t → R.u.det p ≠ 0 → R.u.det q ≠ 0 →
    Ev (count R.v.D (uIcc s t) = count R.u.D (uIcc p q))

/-- Short shear averages. -/
def Samples : Prop :=
  ∀ ⦃p⦄ ⦃t t' : Hy ℝ⦄, When p t → R.u.det p ≠ 0 → Ev (t' ∈ band) → Short (t' - t) →
    Near (𝓝 (R.u.shearSq p + focusing W.g (R.u.r p))) (R.v.shearAvg t t')

end Study

end

/-! ### Milestones -/

class TrackAPI : Prop where
  tracks {Y : Mfd 3} [Pack Y] [Freq] {W : World Y} (R : Study W) : R.Tracks

class IdentifyAPI : Prop where
  identified {Y : Mfd 3} [Pack Y] [Freq] (W : World Y) (i : Disk Y) : (W.lab i).Identified

class FollowAPI : Prop where
  follows {Y : Mfd 3} [Pack Y] [Freq] {W : World Y} (R : Study W) : R.Follows

class CountAPI : Prop where
  finite {Y : Mfd 3} [Pack Y] {g : MetricField Y} {x u} :
    OnStage g → Shoots g x u → (zeros u.D band).Finite
  counts {Y : Mfd 3} [Pack Y] [Freq] {W : World Y} (R : Study W) : R.Counts

variable [Freq] {Y : Mfd 3} [Pack Y] {W : World Y}

lemma Study.tracks [TrackAPI] (R : Study W) : R.Tracks := TrackAPI.tracks R

lemma World.identified [IdentifyAPI] (W : World Y) (i : Disk Y) :
    (W.lab i).Identified := IdentifyAPI.identified W i

lemma Study.follows [FollowAPI] (R : Study W) : R.Follows := FollowAPI.follows R

end Study

/-! ## Estimates on a panel and background lab -/

section Lab

section

variable {E F : Type} [NormedAddCommGroup E] {z w : E} {x y : Hy E}

lemma near_of_finite [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ z : E, Near (𝓝 z) x := by
  obtain ⟨C, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (C := C) (by simpa using h)

lemma near_gap (hx : Near (𝓝 z) x) (hy : Near (𝓝 z) y) : ‖x - y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa using (hx.sub hy).norm)

lemma near_unit {z : ℝ} {t : Hy ℝ} (ht : Near (𝓝 z) t) (hn : z ≠ 0) : t ≐ 1 := by
  refine ⟨by ugrow [near_finite ht], ?_⟩
  by_contra h
  exact hn (ht.unique (near_zero_iff.mpr h))

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

lemma cd_gap (hx : Near (𝓝 z) x) (hy : Near (𝓝 z) y) (cd : ContDiffAt ℝ ∞ f z) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  obtain ⟨K, s, hs, lip⟩ := (cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  rw [lipschitzOnWith_iff_dist_le_mul] at lip
  have w := ((hx.mem hs).and (hy.mem hs)).mono fun hh => lip _ hh.1 _ hh.2
  simp only [dist_eq_norm] at w
  vgrow [w]

lemma cd_gap' (hx : Near (𝓝 z) x) (hy : Near (𝓝 w) y)
    (hz : ContDiffAt ℝ ∞ f z) (hw : ContDiffAt ℝ ∞ f w) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  by_cases e : z = w
  · subst w
    exact cd_gap hx hy hz
  have h := near_unit (hx.sub hy).norm (by simp [sub_eq_zero, e])
  vgrow [h, near_finite ((hx.map_nhds hz.continuousAt).sub (hy.map_nhds hw.continuousAt))]

lemma cd_deriv (hx : Near (𝓝 z) x) (cd : ContDiffAt ℝ ∞ f z) :
    ‖fderiv ℝ f x‖ ≲ 1 :=
  near_finite (hx.map_nhds (cd.continuousAt_fderiv (by simp)))

end

/-- States in the panel with nonzero lapse. -/
structure RegularState (U : Set (V 3)) (z : State) : Prop where
  mem : z.1 ∈ plank U
  nz : z.2 0 0 ≠ 0

variable {U : Set (V 3)} {g : G} {a a' : Hy G} {x y : Hy State} {z : State}

lemma component_cont : Continuous (fun x : State => x.2 0 0) :=
  continuous_snd.matrix_elem _ _

lemma Site.shadow (h : Site U a x) : ∃ z, RegularState U z ∧ Near (𝓝 z) x := by
  obtain ⟨z, n⟩ := near_of_finite h.bound
  refine ⟨_, ⟨?_, ?_⟩, n⟩
  · obtain ⟨p, hp, np⟩ := h.point.near
    rwa [n.fst.unique np]
  · intro e
    have w := n.map_nhds component_cont.continuousAt
    rw [e] at w
    exact near_zero_iff.mp w h.nondeg.2

lemma RegularState.site (h : RegularState U z) (n : Near (𝓝 z) x)
    (ht : Ev (x.1 0 ∈ band)) (hv : Ev (Valid a x)) :
    Site U a x :=
  ⟨⟨ht, _, h.mem, n.fst⟩, hv, near_finite n.snd,
    near_unit (n.map_nhds component_cont.continuousAt) h.nz⟩

lemma RegularState.lap_cd (h : RegularState U z) :
    ContDiffAt ℝ ∞ (fun z : State => lapse z.2) z := Optic.lap_cd h.nz

lemma RegularState.field_cd (h : RegularState U z) (hg : Regular U g) :
    ContDiffAt ℝ ∞ (field g) z := Optic.field_cd (hg _ h.mem).1 h.nz

lemma RegularState.tidal_cd (h : RegularState U z) (hg : Regular U g) :
    ContDiffAt ℝ ∞ (tidal g) z := Optic.tidal_cd (hg _ h.mem).1

namespace Site

lemma reg (h : Site U a x) (ho : IsOpen U) : Ev (RegularState U x) :=
  ((h.point.mem ho).and h.nz).mono fun hh => ⟨hh.1, hh.2⟩

lemma field_finite (h : Site U a x) (hg : Regular U g) : ‖field g x‖ ≲ 1 := by
  obtain ⟨z, r, n⟩ := h.shadow
  exact near_finite (n.map_nhds (r.field_cd hg).continuousAt)

lemma tidal_finite (h : Site U a x) (hg : Regular U g) : ‖tidal g x‖ ≲ 1 := by
  obtain ⟨z, r, n⟩ := h.shadow
  exact near_finite (n.map_nhds (r.tidal_cd hg).continuousAt)

lemma field_diff (h : Site U a x) (k : Site U a' y) (hg : Regular U g) :
    ‖field g x - field g y‖ ≲ ‖x - y‖ := by
  obtain ⟨z, r, n⟩ := h.shadow
  obtain ⟨z', r', n'⟩ := k.shadow
  exact cd_gap' n n' (r.field_cd hg) (r'.field_cd hg)

lemma tidal_diff (h : Site U a x) (k : Site U a' y) (hg : Regular U g) :
    ‖tidal g x - tidal g y‖ ≲ ‖x - y‖ := by
  obtain ⟨z, r, n⟩ := h.shadow
  obtain ⟨z', r', n'⟩ := k.shadow
  exact cd_gap' n n' (r.tidal_cd hg) (r'.tidal_cd hg)

end Site

lemma force_zero (g : G) : force g (fun _ => 0) = tidal g := by
  funext z
  simp [force]

section
open SmoothBranching.Extensions
variable [Freq] {d : Hy ℝ} {p : Hy (ℝ → State)}

/-- Even along an actual Step, can always freeze the background tidal matrix. -/
lemma Step.freeze (h : Step U a d p) (b : FieldBound U a)
    (ho : IsOpen U) (hg : Regular U g) :
    ‖avg (tidal g ∘ p) - tidal g (p 0)‖ ≺ₛ 1 := by
  apply avg.freeze
  · have r : Ev (∀ t ∈ band, RegularState U (p t)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (h.site t ht).reg ho
    filter_upwards [r, h.run.cont] with i r c t ht
    exact ((r t ht).tidal_cd hg).continuousAt.comp_continuousWithinAt (c t ht)
  · intro t ht
    exact ((subpow.of_bound ((h.site t ht).tidal_diff h.start hg)).trans
      (h.move b ht)).trans_strict h.short.tiny

/-- The background family satisfies the local assumptions with zero corrector. -/
lemma ready_zero (ho : IsOpen U) (hg : Regular U g) :
    Ready U g g (fun _ => 0) := by
  have fb : FieldBound U g := fun h => subpow.of_bound (h.field_finite hg)
  refine ⟨ho, hg, .of_forall hg, ?_, ?_⟩
  · intro x _
    simp only [sub_self, norm_zero]
    ugrow []
  refine ⟨?_, @fb, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    exact .of_forall ⟨contDiffAt_const, Matrix.isSymm_zero, by simp, by simp⟩
  · intro z _
    vgrow []
  · intro z h
    simpa only [force_zero] using subpow.of_bound (h.tidal_finite hg)
  · intro d z _
    simp only [sub_self, avg.const]
    vgrow []
  · intro d z _
    simp only [Function.comp_def, avg.const]
    vgrow []
  · intro d z y h k e
    simp only [force_zero]
    refine (h.freeze fb ho hg).norm_gap_trans
      (Budget.StrictBound.norm_gap_trans ?_ (k.freeze fb ho hg).norm_gap_symm)
    exact (subpow.of_bound (h.start.tidal_diff k.start hg)).trans_strict e

namespace Lab
variable (L : Lab)

def bg : Lab := ⟨L.U, L.g, L.g, fun _ => 0, ready_zero L.ready.op L.ready.reg⟩

lemma bg_F : Ev (L.bg.F = L.T) := .of_forall (force_zero L.g)

lemma metric (h : Site L.U L.a x) :
    Ev (Coord.IsMetricAt ∞ L.a x.1 ∧ Sliced (L.a x.1)) :=
  (L.ready.smooth.and (h.point.mem L.ready.op)).mono fun hh => hh.1 _ hh.2

lemma actual_near {x : Hy X} {z : X} (m : z ∈ plank L.U)
    (n : Near (𝓝 z) x) (ht : Ev (x 0 ∈ band)) : Near (𝓝 (L.g z)) (L.a x) :=
  near_sub (n.map_nhds (L.ready.reg _ m).1.contDiffAt.continuousAt)
    (L.ready.close ⟨ht, _, m, n⟩).strict

end Lab

omit [Freq] in
lemma frame_limit {m F : Mat 4 4} {h A : Hy (Mat 4 4)}
    (hm : Near (𝓝 m) h) (hF : Near (𝓝 F) A) (hv : Ev (IsFrame h A)) :
    IsFrame m F := by
  have nt : Near (𝓝 Fᵀ) Aᵀ := hF.map_nhds continuousAt_id.matrix_transpose
  exact ((nt.mul hm).mul hF).eq_of_const hv

lemma Lab.valid_limit (L : Lab) (h : Site L.U L.a x)
    (r : RegularState L.U z) (n : Near (𝓝 z) x) :
    Valid L.g z :=
  frame_limit (L.actual_near r.mem n.fst h.point.time) n.snd h.valid

def World.bg {Y : Mfd 3} [Pack Y] (W : World Y) : World Y :=
  ⟨W.g, W.g, fun _ _ => 0, W.background, .of_forall W.background, fun i => (W.lab i).bg.ready⟩

end

/-- Compact state footprint inside the panel. For persistence arguments. -/
structure Tube (U : Set (V 3)) (K : Set State) : Prop where
  compact : IsCompact K
  spatial {z : State} : z ∈ K → sp z.1 ∈ U
  nz {z : State} : z ∈ K → z.2 0 0 ≠ 0

lemma RegularState.tube (h : RegularState U z) (ho : IsOpen U) :
    ∃ K, Tube U K ∧ z ∈ interior K := by
  have m : {y : State | sp y.1 ∈ U ∧ y.2 0 0 ≠ 0} ∈ 𝓝 z :=
    inter_mem ((ho.preimage (continuous_sp.comp continuous_fst)).mem_nhds h.mem.2)
      ((isOpen_ne_fun component_cont continuous_const).mem_nhds h.nz)
  obtain ⟨d, hd, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  exact ⟨_, ⟨isCompact_closedBall .., fun hy => (sub hy).1, fun hy => (sub hy).2⟩,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hd)⟩

lemma Tube.site {K} (H : Tube U K) (m : Ev (x ∈ K))
    (ht : Ev (x.1 0 ∈ band)) (hv : Ev (Valid a x)) :
    Site U a x := by
  obtain ⟨z, hz, n⟩ := H.compact.exists_near m
  have t := (n.fst.apply 0).closed isClosed_Icc ht
  exact RegularState.site ⟨⟨t, H.spatial hz⟩, H.nz hz⟩ n ht hv

end Lab

/-! ## State and cumulative errors on local trajectories -/

section Cruise

open SmoothBranching.Stat.Freq (N)

variable [Freq]

/-- Arc in a lab. -/
structure Cruise (L : Lab) (I : Leg) (b : Hy Arc) : Prop where
  coasts : Ev (Coasts L.a I.dom b)
  site {t : Hy ℝ} : I.Has t → Site L.U L.a (b.z t)

variable {L : Lab} {I : Leg} {b c : Hy Arc} {s t d : Hy ℝ}

lemma short_exists : ∃ d : Hy ℝ, Short d ∧ Ev (0 < d) := by
  exact ⟨N ^ (-0.75 : ℝ), ⟨by ugrow [Freq.large, Freq.huge.pos], .rfl⟩,
    Freq.huge.pos.mono fun h => Real.rpow_pos_of_pos h _⟩

lemma Short.shorter (h : Short d) : ∃ e : Hy ℝ, Short e ∧ e ≺ₛ d := by
  have v : Real.sqrt |d * N⁻¹| ≺ₛ d := by ugrow [Freq.huge.pos, h.lower]
  exact ⟨_, ⟨by ugrow [Freq.huge.pos, h.lower], v.bound.trans h.upper⟩, v⟩

/-- Local velocity mismatch. -/
abbrev Lab.err (L : Lab) : Hy (State → State) :=
  fun z => field L.a z - field L.g z

namespace Cruise
open scoped SmoothBranching.Ultra.VPrice.Fall
variable (h : Cruise L I b)
include h

lemma active (ht : I.Has t) : Ev (t ∈ band) := by
  filter_upwards [ht.ev, (h.site ht).point.time, h.coasts] with i ht m hc
  rwa [hc.time t ht] at m

lemma len : I.len ≲ 1 := by
  unfold Leg.len
  ugrow [band_bound (h.active I.left), band_bound (h.active I.right)]

lemma dz : Trend I b.z (field L.a ∘ b.z) :=
  h.coasts.mono fun h => h.flight.ode

lemma clock : Trend I b.affine b.lap :=
  h.coasts.mono fun h => h.clock

lemma step (hd : Short d) (e : Edge I t d) : Step L.U L.a d (b.z ∘ edge t d) :=
  ⟨hd, fun _ ht => h.site (e.has ht),
    (h.dz.ev.and e.maps).mono fun hh => hh.1.comp (edge_rate _ _) hh.2⟩

lemma move (ht : I.Has t) (hs : I.Has s) : ‖b.z t - b.z s‖ ≲ₛ t - s := by
  obtain ⟨u, hu, w⟩ := h.dz.speed ht hs
  simp only [Function.comp_apply] at w
  ugrow [w, L.ready.correct.field_bound (h.site hu)]

lemma lap_order (ht : I.Has t) : b.lap t ≐ 1 :=
  (h.site ht).lapse_order

lemma lap_slow : Slow I subpow 1 b.lap := by
  refine ⟨fun ht => by ugrow [h.lap_order ht], ?_⟩
  let f : State → ℝ := fun z => lapse z.2
  let A := fderiv ℝ f
  refine ⟨_, h.dz.map (f := f) (L := fun t => A (b.z t)) ?_, ?_⟩
  · intro t ht
    exact (h.site ht).nz.mono fun h => ((lap_cd h).differentiableAt (by simp)).hasFDerivAt
  · intro t ht
    change I.len * ‖A (b.z t) (field L.a (b.z t))‖ ≲ₛ 1
    obtain ⟨_, r, n⟩ := (h.site ht).shadow
    have bd : ‖A (b.z t)‖ ≲ 1 := cd_deriv n r.lap_cd
    mvbound [bd, L.ready.correct.field_bound (h.site ht)]
    ugrow [h.len]

lemma field_over : Over I (field L.a ∘ b.z) :=
  h.dz.cont.map (p := field L.a) fun _ ht =>
    ((L.metric (h.site ht)).and (h.site ht).nz).mono fun hh =>
      (field_cd hh.1.1 hh.2).continuousAt

lemma bg_over : Over I (field L.g ∘ b.z) :=
  h.dz.cont.map (p := field L.g) fun _ ht =>
    ((h.site ht).reg L.ready.op).mono fun r => (r.field_cd L.ready.reg).continuousAt

lemma err_over : Over I (L.err ∘ b.z) := h.field_over.sub h.bg_over

lemma T_over : Over I (L.T ∘ b.z) :=
  h.dz.cont.map (p := L.T) fun _ ht =>
    ((h.site ht).reg L.ready.op).mono fun r => (r.tidal_cd L.ready.reg).continuousAt

lemma S_over : Over I (L.S ∘ b.z) :=
  h.dz.cont.map (p := L.S) fun _ ht =>
    (L.ready.correct.smooth (h.site ht)).mono fun hh => hh.1.continuousAt

lemma F_over : Over I (L.F ∘ b.z) :=
  h.dz.cont.map (p := L.F) fun _ ht =>
    ((L.metric (h.site ht)).and (L.ready.correct.smooth (h.site ht))).mono fun hh =>
      force_cont hh.1.1 hh.2.1

lemma T_bound (ht : I.Has t) : ‖L.T (b.z t)‖ ≲ 1 :=
  (h.site ht).tidal_finite L.ready.reg

lemma err_bound (ht : I.Has t) : ‖L.err (b.z t)‖ ≲ₛ 1 :=
  (L.ready.correct.field_bound (h.site ht)).norm_sub
    (subpow.of_bound ((h.site ht).field_finite L.ready.reg))

lemma S_bound (ht : I.Has t) : ‖L.S (b.z t)‖ ≲ₛ 1 :=
  L.ready.correct.bound (h.site ht)

lemma F_bound (ht : I.Has t) : ‖L.F (b.z t)‖ ≲ₛ 1 :=
  L.ready.correct.force_bound (h.site ht)

end Cruise

lemma Cumul.of_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R M : Hy ℝ} {v : Hy (ℝ → E)} (hd : Short d) (gap : d ≺ₛ R)
    (len : I.len * M ≲ₛ R)
    (hv : Over I v)
    (bound : ∀ {t : Hy ℝ}, I.Has t → ‖v t‖ ≲ₛ 1)
    (mean : ∀ t : Hy ℝ, Edge I t d → ‖avg (v ∘ edge t d)‖ ≺ₛ M) :
    Cumul I subpow R v :=
  .of_edge hv hd.nz (fun _ ht => by ugrow [bound ht, gap])
    (fun t e => by ugrow [mean t e, len, gap.nz])

/-- Scale for testing the ordinary mean assumptions, e.g.
1 or the length of a short interval. -/
structure Resolution (I : Leg) (R : Hy ℝ) : Prop where
  gap : ∃ d : Hy ℝ, Short d ∧ d ≺ₛ R
  len : I.len ≲ₛ R

lemma Short.resolution (h : Short I.len) : Resolution I I.len :=
  ⟨h.shorter, .rfl⟩

namespace Cruise
variable (h : Cruise L I b)
include h

lemma resolution : Resolution I 1 := by
  obtain ⟨d, hd, -⟩ := short_exists
  exact ⟨⟨_, hd, hd.tiny⟩, subpow.of_bound h.len⟩

variable {R : Hy ℝ}

lemma S_cumul (res : Resolution I R) : Cumul I subpow R (L.S ∘ b.z) := by
  obtain ⟨d, hd, gap⟩ := res.gap
  refine .of_step (M := 1) hd gap (by simpa using res.len) h.S_over h.S_bound ?_
  intro t e
  exact L.ready.correct.mean (h.step hd e)

lemma err_cumul : Cumul I subpow 1 (L.err ∘ b.z) := by
  obtain ⟨d, hd, gap⟩ := h.resolution.gap
  refine .of_step (M := 1) hd gap (by simpa using h.resolution.len) h.err_over h.err_bound ?_
  intro t e
  exact L.ready.correct.field_mean (h.step hd e)

lemma F_cumul (id : L.Identified) (res : Resolution I R) :
    Cumul I subpow R (fun t => L.F (b.z t) - L.T (b.z t)) := by
  obtain ⟨d, hd, gap⟩ := res.gap
  refine .of_step (M := 1) hd gap (by simpa using res.len) (h.F_over.sub h.T_over) ?_ ?_
  · exact fun ht => (h.F_bound ht).norm_sub (subpow.of_bound (h.T_bound ht))
  · intro t e
    have st := h.step hd e
    have fr := st.freeze L.ready.correct.fieldBound L.ready.op L.ready.reg
    apply strict_of_ev (avg.sub (e.over h.F_over) (e.over h.T_over))
    exact (id st).norm_gap_trans fr.norm_gap_symm

variable {B : Budget}

/-- Gronwall on states. Quantitative, also needed locally for the
force identification argument. -/
lemma compare_state (k : Cruise L.bg I c)
    (rem : Cumul I B R (L.err ∘ b.z))
    (init : ‖b.z I.a - c.z I.a‖ ≺[B] R)
    (ht : I.Has t) :
    ‖b.z t - c.z t‖ ≺[B] R := by
  have wz : Trend I c.z (field L.g ∘ c.z) := k.dz
  have cw : Over I (field L.g ∘ c.z) := k.field_over
  have sub := Leg.part I.left ht
  refine ((h.dz.sub wz).mono sub).gronwall (sub.len.trans h.len)
    ((h.bg_over.sub cw).mono sub) ?_ ?_ init
  · intro u hu
    have m := sub.has hu
    exact (h.site m).field_diff (k.site m) L.ready.reg
  · simpa only [Lab.err, Function.comp_def, sub_sub_sub_cancel_right] using rem.mono sub

lemma compare_clock (k : Cruise L.bg I c)
    (init : Ev (b.affine I.a = c.affine I.a))
    (cmp : ∀ u : Hy ℝ, I.Has u → ‖b.z u - c.z u‖ ≺[B] R)
    (ht : I.Has t) :
    ‖b.affine t - c.affine t‖ ≺[B] R := by
  have hv (u : Hy ℝ) (hu : I.Has u) : I.len * ‖b.lap u - c.lap u‖ ≺[B] R := by
    have e : ‖b.lap u - c.lap u‖ ≺[B] R :=
      (B.of_bound ((h.site hu).lapse_diff (k.site hu))).trans_strict (cmp u hu)
    ugrow [e, h.len]
  refine strict_of_ev ?_ ((h.clock.sub k.clock).strict hv ht I.left)
  filter_upwards [init] with i e
  rw [e, sub_self, sub_zero]

end Cruise

/-! ### Corrected Jacobi equations -/

def Lab.y (L : Lab) [UIdx] (b : Arc) (t : ℝ) : Screen :=
  b.P t + L.S (b.z t) * b.D t

def Lab.dx (L : Lab) [UIdx] (b : Arc) (t : ℝ) : Screen :=
  b.lap t • (L.y b t - L.S (b.z t) * b.D t)

def Lab.dy (L : Lab) [UIdx] (b : Arc) (t : ℝ) : Screen :=
  b.lap t • (-(L.F (b.z t) * b.D t) + L.S (b.z t) * L.y b t)

/-- Corrector velocity less lapse times tidal curvature. -/
def Lab.rest (L : Lab) [UIdx] (b : Arc) (t : ℝ) : Screen :=
  b.lap t • (L.S (b.z t) * L.S (b.z t) - L.F (b.z t))

namespace Cruise
open scoped SmoothBranching.Ultra.VPrice
variable (h : Cruise L I b)
include h

lemma dS : Trend I (L.S ∘ b.z)
    (fun t => b.lap t • tidal L.a (b.z t) + L.rest b t) := by
  have r : Trend I (L.S ∘ b.z) (fun t => fderiv ℝ L.S (b.z t) (field L.a (b.z t))) :=
    h.dz.map (f := L.S) (L := fun t => fderiv ℝ L.S (b.z t))
      (fun _ ht => (L.ready.correct.smooth (h.site ht)).mono
        fun hh => (hh.1.differentiableAt one_ne_zero).hasFDerivAt)
  apply r.eq
  intro t _
  apply Ev.of_forall
  intro i
  unfold Lab.rest Lab.F force Arc.lap field
  rw [map_smul, ← smul_add]
  congr 1
  abel

lemma dx : Trend I b.D (L.dx b) :=
  h.coasts.mono fun hc => hc.jacobi.dx.eq fun _ _ => by
    simp only [Lab.dx, Lab.y, add_sub_cancel_right]

omit h [Freq] in
private lemma normalize (x p S T F : Screen) (l : ℝ) :
    l • (-(T * x)) + ((l • T + l • (S * S - F)) * x + S * (l • p))
      = l • (-(F * x) + S * (p + S * x)) := by
  rw [← smul_add, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_add]
  rw [add_mul, sub_mul, mul_add S, mul_assoc]
  congr 1
  abel

lemma dy : Trend I (L.y b) (L.dy b) :=
  (h.dS.ev.and h.coasts).mono fun hh =>
    (hh.2.jacobi.dp.add (hh.1.mm hh.2.jacobi.dx)).eq fun _ _ => normalize ..

lemma rest_bound (ht : I.Has t) : ‖L.rest b t‖ ≲ₛ 1 := by
  unfold Lab.rest
  mvgrow [h.lap_order ht, h.S_bound ht, h.F_bound ht]

lemma dx_bound {R : Hy ℝ} (ht : I.Has t)
    (hx : ‖b.D t‖ ≲ₛ R) (hy : ‖L.y b t‖ ≲ₛ R) :
    ‖L.dx b t‖ ≲ₛ R := by
  unfold Lab.dx
  mvgrow [h.lap_order ht, h.S_bound ht, hx, hy]

lemma dy_bound {R : Hy ℝ} (ht : I.Has t)
    (hx : ‖b.D t‖ ≲ₛ R) (hy : ‖L.y b t‖ ≲ₛ R) :
    ‖L.dy b t‖ ≲ₛ R := by
  unfold Lab.dy
  mvgrow [h.lap_order ht, h.S_bound ht, h.F_bound ht, hx, hy]

lemma slow {R : Hy ℝ} (hx : ∀ t : Hy ℝ, I.Has t → ‖b.D t‖ ≲ₛ R)
    (hy : ∀ t : Hy ℝ, I.Has t → ‖L.y b t‖ ≲ₛ R) :
    Slow I subpow R b.D ∧ Slow I subpow R (L.y b) := by
  refine ⟨⟨fun ht => hx _ ht, _, h.dx, ?_⟩, ⟨fun ht => hy _ ht, _, h.dy, ?_⟩⟩
  · exact fun t ht => by ugrow [h.len, h.dx_bound ht (hx t ht) (hy t ht)]
  · exact fun t ht => by ugrow [h.len, h.dy_bound ht (hx t ht) (hy t ht)]

end Cruise

variable {v r : Hy (ℝ → Screen)} {T R : Hy ℝ}

lemma Cumul.mm (h : Cumul I subpow T v) (g : Slow I subpow R r)
    (nz : Ev (R ≠ 0)) :
    Cumul I subpow (T * R) (fun t => v t * r t) :=
  h.bi g matrixMulB nz

lemma Cumul.mm_one (h : Cumul I subpow T v) (g : Slow I subpow 1 r) :
    Cumul I subpow T (fun t => v t * r t) :=
  h.bi_one g matrixMulB

end Cruise

/-! ## Comparing with a reference ray in panels -/

section StudyView

variable {p q : ℝ} {s t : Hy ℝ} {I J : Leg}

namespace When

lemma exists_of (ht : Ev (t ∈ band)) : ∃ p, When p t := by
  obtain ⟨p, m, n⟩ := isCompact_Icc.exists_near ht
  exact ⟨_, m, ht, n⟩

lemma const (mp : p ∈ band) : When p p :=
  ⟨mp, .of_forall mp, .const _⟩

lemma unique (h : When p t) (k : When q t) : p = q :=
  h.near.unique k.near

lemma within (h : When p t) : Near (𝓝[band] p) t :=
  h.near.within h.active

lemma map {α : Type} [TopologicalSpace α] {f : ℝ → α}
    (h : When p t) (hf : ContinuousOn f band) :
    Near (𝓝 (f p)) (f t) :=
  h.within.map (hf _ h.mem)

lemma offset (h : When p s) (ht : Ev (t ∈ band)) (e : t - s ≺ 1) :
    When p t :=
  ⟨h.mem, ht, near_sub h.near (by ugrow [e])⟩

lemma advance (h : When p s) {r : Hy ℝ} (hr : Ev (0 < r)) (small : r ≺ 1) :
    ∃ t : Hy ℝ, When p t ∧ Ev (|t-s| = r) := by
  have m := (near_zero_iff.mpr small).ev_lt (.const (1/2)) (by norm_num)
  have k : Ev (∃ t ∈ band, |t-s| = r) := by
    filter_upwards [h.active, hr, m] with i hs hp m
    rcases le_total s (1/2) with lo | hi
    · exact ⟨s+r, ⟨add_nonneg hs.1 hp.le, by linarith only [lo, m]⟩, by simp [abs_of_pos hp]⟩
    · exact ⟨s-r, ⟨sub_nonneg.mpr (m.le.trans hi), (sub_le_self _ hp.le).trans hs.2⟩,
        by simp [abs_of_pos hp]⟩
  obtain ⟨t, ht⟩ := ev_exists.mp k
  exact ⟨_, h.offset ht.left (by ugrow [small, ht.right]), ht.right⟩

lemma between (h : When p I.a) (k : When q I.b) (ht : I.Has t) :
    ∃ u ∈ uIcc p q, When u t := by
  have m : Ev (t ∈ band) := by
    filter_upwards [ht.ev, h.active, k.active] with i ht ha hb
    exact ordConnected_Icc.uIcc_subset ha hb ht
  obtain ⟨u, w⟩ := exists_of m
  refine ⟨_, ⟨?_, ?_⟩, w⟩
  · exact le_of_tendsto_of_tendsto (h.near.tendsto.min k.near.tendsto) w.near.tendsto ht.ev.left
  · exact le_of_tendsto_of_tendsto w.near.tendsto (h.near.tendsto.max k.near.tendsto) ht.ev.right

/-- Propagation principle: if the property survives through each local
window, it survives throughout. -/
lemma propagate (Good : ℝ → Hy ℝ → Prop)
    (ws : When p s) (gs : Good p s)
    (step : ∀ x ∈ band, ∃ W : ℝ → Prop, (∀ᶠ y in 𝓝[band] x, W y) ∧
      ∀ (I : Leg) (u v : ℝ), When u I.a → When v I.b →
        (∀ y ∈ uIcc u v, W y) → Good u I.a → Good v I.b)
    (wt : When q t) : Good q t := by
  have shift {x : ℝ} {s t : Hy ℝ} (a : When x s) (b : When x t) :
      Good x s → Good x t := by
    obtain ⟨W, n, w⟩ := step x a.mem
    have wx := mem_of_mem_nhdsWithin a.mem n
    exact w ⟨s,t⟩ _ _ a b (by simpa using wx)
  classical
  let f := fun x => decide (Good x x)
  have c : ContinuousOn f band := by
    intro x hx
    obtain ⟨W, n, w⟩ := step x hx
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp n
    apply tendsto_const_nhds.congr'
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr)] with y hy
    have hm : ∀ z ∈ uIcc x y, W z := fun z hz => sub
      ⟨(convex_ball x r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hy.2 hz,
       ordConnected_Icc.uIcc_subset hx hy.1 hz⟩
    exact decide_eq_decide.mpr
      ⟨w ⟨x,y⟩ _ _ (const hx) (const hy.1) hm,
       w ⟨y,x⟩ _ _ (const hy.1) (const hx) (by rwa [uIcc_comm])⟩
  apply shift (const wt.mem) wt
  exact (decide_eq_decide.mp (band_conn.constant c ws.mem wt.mem)).mp
    (shift ws (const ws.mem) gs)

end When

variable {Y : Mfd 3} [Pack Y] {i : Disk Y}

namespace Looks
variable {x : StateOn Y} {y y' : Hy (StateOn Y)}

private lemma event_aux (hx : Inside i x) (hy : Ev (Inside i y))
    (n : Near (𝓝 (see i x)) (see i y)) :
    Near (𝓝 x.event) y.event := by
  have c := (panel i).continuousAt_symm hx.target
  have h := n.fst.map_nhds c
  change Near (𝓝 (here i (see i x)).event) (here i (see i y)).event at h
  rw [hx.here_see] at h
  exact h.congr (hy.mono fun m => congrArg StateOn.event m.here_see)

lemma event (h : Looks x y) : Near (𝓝 x.event) y.event :=
  event_aux (preferred_inside x) (h (preferred_inside x)).1 (h (preferred_inside x)).2

lemma level_near (h : Looks x y) : Near (𝓝 (level x)) (level y) := h.event.fst

lemma of_see (hx : Inside i x) (hy : Ev (Inside i y))
    (n : Near (𝓝 (see i x)) (see i y)) : Looks x y := by
  intro j hj
  have k : Ev (Inside j y) := (event_aux hx hy n).open (panel j).open_source hj
  refine ⟨k, ?_⟩
  rw [← swing_see hx hj]
  exact (n.map_nhds (swing_cd i j).continuous.continuousAt).congr
    ((hy.and k).mono fun hh => swing_see hh.1 hh.2)

lemma congr (h : Looks x y) (e : Ev (y = y')) : Looks x y' := by
  intro i hx
  refine ⟨?_, (h hx).2.congr (e.mono fun e => congrArg _ e)⟩
  filter_upwards [e, (h hx).1] with i e m
  rwa [← e]

lemma of_here {z : State} {w : Hy State} (hz : z.1 ∈ (panel i).target)
    (n : Near (𝓝 z) w) : Looks (here i z) (here i w) := by
  have m := n.fst.open (panel i).open_target hz
  refine of_see (here_inside hz) (m.mono fun h => here_inside h) ?_
  rw [see_here hz]
  exact n.congr (m.mono fun h => (see_here h).symm)

end Looks

namespace Study
variable [Freq] {W : World Y} (R : Study W)

lemma when_launch : When (level R.x) (level R.y) :=
  ⟨R.refRay.level_mem, R.test.mono fun h => h.level_mem, R.launch.level_near⟩

lemma looks_start : Looks (R.u.r (level R.x)) (R.v.r (level R.y)) := by
  rw [R.refRay.start]
  exact R.launch.congr (R.test.mono fun h => h.start.symm)

lemma visible_exists (hp : p ∈ band) : ∃ i, R.Visible i p :=
  ⟨_, preferred_inside _, (core_precinct (preferred_core (R.refRay.ray.level_mem hp))).2⟩

lemma inside_ref (ws : When p s) (hi : Inside i (R.u.r p)) :
    Ev (Inside i (R.u.r s)) :=
  ws.within.mem (R.refRay.ray.inside ws.mem hi)

lemma see_ref (ws : When p s) (hi : Inside i (R.u.r p)) :
    Near (𝓝 (see i (R.u.r p))) (see i (R.u.r s)) :=
  ws.within.map (R.refRay.ray.see_cont ws.mem hi)

/-- Reference trajectory visible throughout the interval. -/
def Exposed (i : Disk Y) (I : Leg) : Prop :=
  ∀ ⦃t : Hy ℝ⦄, I.Has t → ∃ p, When p t ∧ R.Visible i p

variable {R}

lemma exposed (a : When p I.a) (b : When q I.b)
    (vis : ∀ z ∈ uIcc p q, R.Visible i z) :
    R.Exposed i I := by
  intro t ht
  obtain ⟨z, m, w⟩ := a.between b ht
  exact ⟨_, w, vis z m⟩

lemma Visible.exposed (v : R.Visible i p) (a : When p I.a) (b : When p I.b) :
    R.Exposed i I :=
  Study.exposed a b (by simpa using v)

lemma Visible.nhds (v : R.Visible i p) (hp : p ∈ band) :
    ∀ᶠ q in 𝓝[band] p, R.Visible i q := by
  have c := R.refRay.ray.see_cont hp v.inside
  have o : IsOpen {z : State | sp z.1 ∈ precinct i} :=
    (precinct_open i).preimage (continuous_sp.comp continuous_fst)
  filter_upwards [R.refRay.ray.inside hp v.inside, c (o.mem_nhds v.spatial)] with q m n
  exact ⟨m, n⟩

lemma Visible.regular (v : R.Visible i p) (hp : p ∈ band) :
    RegularState (precinct i) (see i (R.u.r p)) :=
  ⟨⟨by rw [see_time]; exact R.refRay.ray.level_mem hp, v.spatial⟩,
    R.refRay.ray.ne W.background hp v.inside⟩

namespace Exposed
variable (h : R.Exposed i I)
include h

lemma mono (sub : J.Sub I) : R.Exposed i J :=
  fun _ ht => h (sub.has ht)

lemma active (ht : I.Has t) : Ev (t ∈ band) := by
  obtain ⟨_, w, -⟩ := h ht
  exact w.active

lemma sub : Ev (I.dom ⊆ band) := by
  have a := h.active I.left
  have b := h.active I.right
  exact (a.and b).mono fun hh => ordConnected_Icc.uIcc_subset hh.1 hh.2

lemma coasts [CurvatureAPI] (m : Ev (∀ t ∈ I.dom, Inside i (R.v.r t))) :
    Ev (Coasts (formula W.a i) I.dom (view i R.v)) := by
  filter_upwards [W.actual, R.test, h.sub, m] with j g v hs m
  exact v.coasts g hs m

lemma reference [CurvatureAPI] : Cruise (W.lab i).bg I (view i R.u) := by
  have m : Ev (∀ t ∈ I.dom, Inside i (R.u.r t)) := Leg.every fun t ht => by
    obtain ⟨_, w, v⟩ := h ht
    exact R.inside_ref w v.inside
  have c : Ev (Coasts (formula W.g i) I.dom (view i R.u)) :=
    (h.sub.and m).mono fun hh => R.refRay.coasts W.background hh.1 hh.2
  refine ⟨c, ?_⟩
  intro t ht
  obtain ⟨_, w, v⟩ := h ht
  refine (v.regular w.mem).site (R.see_ref w v.inside) ?_
    ((c.and ht.ev).mono fun hh => hh.1.valid _ hh.2)
  filter_upwards [w.active] with j w
  change (see i (R.u.r t)).1 0 ∈ band
  rw [see_time]; exact R.refRay.ray.level_mem w

end Exposed

variable (R)

/-- With state convergence at one time, the tick converges there too. -/
lemma tick_of (w : When p t) (h : Looks (R.u.r p) (R.v.r t)) :
    Near (𝓝 (tick (R.u.r p))) (tick (R.v.r t)) := by
  obtain ⟨i, v⟩ := R.visible_exists w.mem
  obtain ⟨m, n⟩ := h v.inside
  rw [v.inside.tick]
  exact (n.map_nhds (v.regular w.mem).lap_cd.continuousAt).congr (m.mono fun k => k.tick.symm)

section
variable [FollowAPI]

lemma det_near (w : When p t) : Near (𝓝 (R.u.det p)) (R.v.det t) :=
  (R.follows.D w).map_nhds continuous_id.matrix_det.continuousAt

lemma det_nz (w : When p t) (nz : R.u.det p ≠ 0) : Ev (R.v.det t ≠ 0) :=
  (R.det_near w).ev_ne (.const 0) nz

end

variable [TrackAPI]

lemma tick_test (w : When p t) :
    Near (𝓝 (tick (R.u.r p))) (tick (R.v.r t)) :=
  R.tick_of w (R.tracks.state w)

lemma inside_test (w : When p t) (hi : Inside i (R.u.r p)) :
    Ev (Inside i (R.v.r t)) :=
  (R.tracks.state w hi).1

lemma see_test (w : When p t) (hi : Inside i (R.u.r p)) :
    Near (𝓝 (see i (R.u.r p))) (see i (R.v.r t)) :=
  (R.tracks.state w hi).2

variable {R}

lemma Visible.site (v : R.Visible i p) (w : When p t) :
    Site (precinct i) (formula W.a i) (see i (R.v.r t)) := by
  refine (v.regular w.mem).site (R.see_test w v.inside) ?_ ?_
  · filter_upwards [R.test, w.active] with j h ww
    rw [see_time]
    exact h.ray.level_mem ww
  · filter_upwards [R.test, w.active, R.inside_test w v.inside] with j h wt m
    exact h.ray.see_valid wt m

lemma Visible.coef_good (v : R.Visible i p) (w : When p t) :
    Ev (DifferentiableWithinAt ℝ (R.coef i) band t ∧
      (R.coef i t).IsSymm ∧ (R.coef i t).trace = 0) := by
  have c := (W.ready i).correct.smooth (v.site w)
  filter_upwards [R.test, w.active, R.inside_test w v.inside, c] with j h wt m c
  have dz := (h.ray.ode i _ wt m).differentiableWithinAt
  exact ⟨(c.1.differentiableAt one_ne_zero).comp_differentiableWithinAt (f := see i ∘ R.v.r) _ dz,
    c.2.1, c.2.2.1⟩

lemma Exposed.inside (h : R.Exposed i I) (ht : I.Has t) :
    Ev (Inside i (R.v.r t)) := by
  obtain ⟨_, w, v⟩ := h ht
  exact R.inside_test w v.inside

lemma Exposed.cruise [CurvatureAPI] (h : R.Exposed i I) :
    Cruise (W.lab i) I (view i R.v) := by
  refine ⟨h.coasts (Leg.every fun _ => h.inside), ?_⟩
  intro t ht
  obtain ⟨_, w, v⟩ := h ht
  exact v.site w

end Study

/-! ### Internal continuation -/

private lemma continue_right {α : Type} [TopologicalSpace α]
    [ConditionallyCompleteLinearOrder α] [OrderTopology α] [DenselyOrdered α]
    {a b : α} (ab : a ≤ b) {s : Set α}
    (c : IsClosed (uIcc a b ∩ s)) (ha : a ∈ s)
    (h : ∀ t ∈ uIcc a b, uIcc a t ⊆ s → s ∈ 𝓝[uIcc a b] t) :
    uIcc a b ⊆ s := by
  rw [uIcc_of_le ab] at *
  rw [inter_comm] at c
  apply c.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha
  intro t ht sub
  have m := h t (Ico_subset_Icc_self ht) (by rwa [uIcc_of_le ht.1])
  exact nhdsWithin_le_of_mem
    (mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)) m

set_option backward.isDefEq.respectTransparency.types false in
lemma continue_closed {a b : ℝ} {s : Set ℝ}
    (c : IsClosed (uIcc a b ∩ s)) (ha : a ∈ s)
    (h : ∀ t ∈ uIcc a b, uIcc a t ⊆ s → s ∈ 𝓝[uIcc a b] t) :
    uIcc a b ⊆ s := by
  rcases le_total a b with le | le
  · exact continue_right le c ha h
  have e (t : ℝ) : (@uIcc ℝᵒᵈ _ a t : Set ℝ) = uIcc a t :=
    Set.ext fun _ => and_comm
  have g := continue_right (α := ℝᵒᵈ) (a := a) (b := b) (s := s) le
  simp only [e] at g
  exact g c ha h

lemma Leg.continue_through (D : Hy (Set ℝ))
    (c : Ev (IsClosed (I.dom ∩ D))) (ha : Ev (I.a ∈ D))
    (h : ∀ u : Hy ℝ, I.Has u → Ev (uIcc I.a u ⊆ D) → Ev (D ∈ 𝓝[I.dom] u)) :
    Ev (I.dom ⊆ D) := by
  have step : Ev (∀ u ∈ I.dom, uIcc I.a u ⊆ D → D ∈ 𝓝[I.dom] u) :=
    Leg.every fun u hu => ev_imp.mpr (h u hu)
  filter_upwards [c, ha, step] with i c ha k
  exact continue_closed c ha k

end StudyView

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
