module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Pipe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.ExteriorAtlas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Plumbing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Launching exterior optical tubes from the venue ([V] N)

We construct one fixed tube for each beam all the way to infinite age, then
truncate. Truncation bounds through early orders are possible by taking the
roughness sufficiently large. The fixed geometry lets us match at the collar:
back there the tubes map into venue beams and cover all nominal rays.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology
open Cyl ER Focus

@[expose] public section

variable {c : Source.Config}

/-- Returning to aligned coordinates via base chart. -/
def Rim.y (r : Rim) (j : Job c) := j.base.psi ∘ r.back

/-- Venue-compatible pipes, for WKB mounting.

Quantifiers matter: the pipes are fixed independently of the frequency scale K.
`returns` and `phase` match with venue beams throughout the collar. Within a pipe
here, any nominal line has definite `margin` from side walls. `cover` reaches
these lines on a slightly reduced collar (because the pipe has a start time).
`isolated` separates pipes to infinite age, even after integer shifts.
`bounds`: length, n-jet and horizon proximity cost K^ε for truncation
at age D log K. -/
structure Pipes (n : ℕ) (D ε : ℝ) (j : Job c) (r : Rim) (p : j.Id → Pipe) : Prop where
  good (i) : (p i).Good n r (r.metric j.root.toCoreModel)
  isolated (i k m) : ∀ x ∈ (p i).image, j.echo m x ∈ (p k).image →
    i = k ∧ m = 0
  bounds (K : Scale) (i) : Ev (Short n ((p i).cut (D * Real.log K.val)) (K.val ^ ε)
    (j.root.H .outer))
  returns (i) : MapsTo (r.y j) ((p i).image ∩ r.collar)
    (interior j.arena ∩ interior ((j.beam i).tube j.G j.w))
  phase (i) : ∀ x ∈ (p i).image ∩ r.collar,
    (j.beam i).phase ∘ r.y j =ᶠ[𝓝 x] (p i).lab 0
  margin (i) : ∃ δ > 0, ∀ x ∈ (p i).image ∩ r.collar, r.y j x ∈ j.lines →
    (p i).margin x δ
  cover : ∀ x ∈ r.collar, rad x ≤ r.R + 0.4 * r.d → r.y j x ∈ j.lines →
    ∃ i m, j.echo m x ∈ interior (p i).image

end

-- begin internal

namespace Plumbing

open Veil Cyl.Cone

/-! Implementation.
Here we match with the interior labels. For each beam use the central
vertex line and the native cones with labels near the nominal ray (`Rig`).
Match in the collar: for a sufficiently close rim, if still in its core,
the inner shot is still within the arena and beam duration. Thus we transfer
phase and coverage to/from interior beams. The pipes are disjoint up to echoes
by inner central chronology of different launch vertices. -/

variable {c : Source.Config} {j : Job c} {v : j.Venue} {R : ℝ} {k : ℕ∞}

def Line.label {s : Station c} (L : Line s R k) (z : X 3) : Pt :=
  X.cons (z 0) (L.dir z)

def Line.small (L : Line j.root R k) (i : j.Id) :=
  L.label ⁻¹' Metric.ball (j.beam i).o (j.w / 2)

lemma Line.small_open (L : Line j.root R k) (i : j.Id) : IsOpen (L.small i) := by
  apply Metric.isOpen_ball.preimage
  have := L.dir_cont
  unfold label
  fun_prop

/-- Desired condition on the rim; will hold by compactness. -/
def Fit (r : Rim) (i : j.Id) :=
  ∀ x ∈ (j.beam i).tube j.G (32 * j.w), 0 ≤ x 0 → j.base.phi x ∈ r.core →
    x ∈ interior j.arena

lemma fits (hd : j.root.Deck j.D) (hv : v.Central R) :
    ∃ η > 0, ∀ r : Rim, r.Close (j.root.H .inner) η → ∀ i : j.Id, Fit r i := by
  let K := (⋃ i : j.Id, {x ∈ (j.beam i).tube j.G (32 * j.w) | 0 ≤ x 0}) \ interior j.arena
  have cp : IsCompact K :=
    (isCompact_iUnion fun i => (hv.beam i).tube_compact 0).diff isOpen_interior
  have pos : ∀ x ∈ K, 0 < j.root.airGap x := by
    rintro x ⟨hx, hn⟩
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    exact lt_of_not_ge fun he => hn (hv.arena hd hx.1 he)
  have cont : ContinuousOn j.root.airGap K := fun x hx =>
    ((gap_cont hd.good (pos x hx)).comp
      (hd.good.solves.charts.phi_reg _).continuousAt).continuousWithinAt
  obtain ⟨η, hη, bound⟩ := cp.exists_forall_le' cont pos
  exact ⟨η, hη, fun r close i x hx ht hp => by_contra fun hn =>
    (close _ hp).not_ge (bound x ⟨mem_iUnion.mpr ⟨i, hx, ht⟩, hn⟩)⟩

/-- One beam and the line supplying its cone coordinates. -/
structure Rig [c.Ready] (v : j.Venue) (R : ℝ) (k : ℕ∞) (i : j.Id) (r : Rim) where
  hv : v.Central R
  hd : j.root.Deck j.D
  L : Line j.root R k
  o : X 3
  label_o : L.label o = (j.beam i).o
  agree : EqOn L.a (j.beam i).a.path
    (Icc (j.tv i - 32 * j.w) (j.tv i + 32 * j.w))
  fit : Fit r i
  launch : L.Launch r o
  rel : launch.pipe.labels ⊆ L.small i

namespace Rig
variable [c.Ready]

variable {i : j.Id} {r : Rim} (d : Rig v R k i r)
local notation "B" => j.beam i
local notation "s" => j.root

abbrev lab := d.L.label
lemma lab_time (z) : d.lab z 0 = z 0 := X.cons_zero ..
lemma lab_dir (z) : X.tail (d.lab z) = d.L.dir z := X.tail_cons ..

lemma center : d.lab d.o = (B).o := d.label_o

lemma inj : Function.Injective d.lab := by
  have e (z) : X.cons (d.lab z 0) (stereo d.L.b (X.tail (d.lab z))) = z := by
    rw [lab_time, lab_dir, Line.dir, stereo_unstereo, X.cons_tail]
  intro z w h
  exact (e z).symm.trans (h ▸ (e w))

abbrev p := d.launch.pipe

include d in
lemma atlas : r.Atlas j.root := d.launch.atlas

abbrev small := d.L.small i

lemma small_o : d.o ∈ d.small := d.rel (interior_subset d.launch.center)

lemma tag {x} (hx : x ∈ d.p.image) : ∃ z ∈ d.small, d.L.Tag r x z :=
  (d.launch.tag hx).imp fun _ h => ⟨d.rel h.1, h.2⟩

/-! ### Changing chart for rays with small labels -/

abbrev port (z) := j.port i (d.lab z)
abbrev align (z) := (B).a.fire j.G (d.lab z)

lemma port_time (z) : (d.port z).time = z 0 := (j.port_time ..).trans (lab_time ..)
lemma port_dir (z) : (d.port z).2 = d.L.dir z := lab_dir ..

variable {t : ℝ} {z : X 3} (hz : z ∈ d.small)
include hz

lemma thin : d.lab z ∈ Labels (B).o (j.w / 2) := by
  refine ⟨?_, (Metric.mem_ball.mp hz).le⟩
  rw [Label, lab_dir]
  exact d.L.unit z

lemma labels : d.lab z ∈ Labels (B).o (32 * j.w) :=
  labels_mono (by linarith [d.hv.pos]) (d.thin hz)

lemma dist_tv : |z 0 - j.tv i| ≤ 32 * j.w := by
  rw [← d.lab_time z]
  exact labels_time (d.labels hz)

lemma slot : |z 0 - j.tv i| ≤ v.T := (d.dist_tv hz).trans d.hv.narrow_T.le

lemma src : d.L.src z = (B).a.pos (z 0) := by
  obtain ⟨a, b⟩ := abs_le.mp (d.dist_tv hz)
  exact congrArg (X.cons _) (d.agree ⟨by linarith, by linarith⟩)

lemma port_src : (d.port z).1 = d.L.src z := by
  rw [d.src hz, ← d.lab_time z]; rfl

lemma euler : (s).euler (d.port z).time ((s).aim (d.port z)) = d.L.fire z := by
  rw [d.hv.lobby.euler_aim d.hd.good (d.hv.port_rad (d.labels hz)),
    Station.launch, d.port_src hz, d.port_dir, ang_of_mem (d.L.unit z)]
  rfl

lemma segment (ht : t ≤ (B).hi) :
    Ray.Segment (s).glass (d.port z).time t ((s).aim (d.port z)) (tube 1) := by
  rw [port, j.port_time]
  exact d.hv.segment_tube d.hd (d.labels hz) ht

lemma inside : (s).airGap (d.port z).1 < 0 :=
  d.hv.port_inside d.hd (d.labels hz)

lemma pilot : (s).Pilot (d.port z).time ((s).aim (d.port z)) :=
  d.hd.good.aim_pilot (d.inside hz) (d.labels hz).1.ne

-- Thus up to beam duration we are in the cone span (provided we're forward)
-- and φ identifies the rays. Near the rim we are indeed strictly forward:
-- gap is positive, so already past horizon crossing.

lemma span (ht : t ∈ Icc (z 0) (B).hi) : t ∈ d.L.span .future z := by
  have h := ((d.pilot hz).segment_iff d.hd.good).mp (d.segment hz ht.2)
  rw [d.euler hz, d.port_time] at h
  exact ⟨ht.1, h⟩

lemma phi (ht : t ≤ (B).hi) :
    j.base.phi (d.align z t) = d.L.path .future z t := by
  rw [align, ← j.port_hit i (d.labels hz).1]
  have h := d.hd.good.euler_land (d.segment hz ht)
  rw [d.euler hz] at h
  conv_rhs at h => rw [d.port_time]
  exact h

lemma forward (ht : t ≤ (B).hi) (hx : d.L.path .future z t ∈ r.near) : z 0 < t := by
  rw [← d.phi hz ht] at hx
  rw [← d.port_time z]
  refine ((d.pilot hz).time_gt d.hd.good).trans ?_
  exact lt_of_not_ge fun he => (d.atlas.room _ hx).not_ge
    ((d.hv.gap_le d.hd (d.labels hz) (d.inside hz) ht).mpr he)

/-! ### Inner matching

While in both core and beam duration the aligned point is in the arena.
So by terminal time the ray is out of the core; and cannot come back. -/

lemma in_arena (ht : t ∈ Icc (z 0) (B).hi) (hx : d.L.path .future z t ∈ r.core) :
    d.align z t ∈ interior j.arena := by
  rw [← d.phi hz ht.2] at hx
  have ht0 := (d.hv.on_side d.hv.toSeams (d.slot hz)).1.le.trans ht.1
  exact d.fit _ (Beam.fire_mem (d.labels hz) ht.2) (by rwa [align, Axis.fire_time]) hx

lemma before_exit (ht : t ∈ d.L.span .future z) (hx : d.L.path .future z t ∈ r.core) :
    t < (B).hi := by
  have hb := d.hv.beam i
  have hm : (B).hi ∈ Icc (z 0) (B).hi :=
    right_mem_Icc.mpr (by rw [← d.lab_time z]; exact (hb.lt_hi (d.labels hz)).le)
  have hs := d.span hz hm
  have hρ : r.ρ (d.L.path .future z (B).hi) < r.R - r.d := by
    by_contra! e
    have mem := d.in_arena hz hm ⟨d.L.region hs, e⟩
    exact hb.exit _ (d.labels hz) (subset_closure (interior_subset mem))
  by_contra! hlate
  have le := d.L.decreases_le d.atlas hs (hρ.le.trans (by
    unfold Rim.B; linarith only [d.atlas.width])) ht hlate
  exact hρ.not_ge (hx.2.trans le)

omit hz in
lemma no_vertex (ht : t ∈ Ioo (z 0) (B).hi) : t ≠ d.lab z 0 :=
  ((d.lab_time z).trans_lt ht.1).ne'

lemma punct (ht : t ∈ Ioo (z 0) (B).hi) :
    d.align z t ∈ interior ((B).tube j.G j.w) := by
  have hw : j.w ≤ 32 * j.w := by linarith [d.hv.pos]
  exact interior_mono Beam.punct_tube
    ((d.hv.beam_of hw i).punct_interior (by linarith [d.hv.pos])
      (Beam.fire_punct (d.thin hz) ht.2.le (d.no_vertex ht))
      ((Axis.fire_time ..).trans_lt ht.2))

lemma center_of_lines (ht : t ∈ Ioo (z 0) (B).hi) (hy : d.align z t ∈ j.lines) : z = d.o := by
  obtain ⟨l, n, hy⟩ := hy
  have hp := d.hv.pos
  have hb := d.hv.beam i
  obtain ⟨rfl, h⟩ := d.hv.isolated i l (-n) _
    (Or.inl (Beam.fire_mem (d.labels hz) ht.2.le))
    (Or.inl (Beam.tube_mono (by linarith) hy))
  rw [h, j.echo_zero] at hy
  have ha := d.no_vertex ht
  have hj := (hb.tube_iff (Beam.fire_punct (d.labels hz) ht.2.le ha) (by linarith)).mp hy
  rw [hb.dec_fire (d.labels hz) ht.2.le ha] at hj
  apply d.inj
  rw [d.center]
  exact dist_le_zero.mp hj.2

variable {x : X 4}

lemma reads (tag : d.L.Tag r x z) (hx : 0.5 ≤ rad x) (hi : r.back x 0 < (B).hi) :
    r.back x 0 ∈ Ioo (z 0) (B).hi ∧ r.y j x = d.align z (r.back x 0) := by
  have path := (d.L.inner d.atlas tag hx).2
  refine ⟨⟨d.forward hz hi.le ?_, hi⟩, ?_⟩
  · rw [path]; exact d.atlas.maps_back ⟨tag.radius.le, hx⟩
  · rw [← d.phi hz hi.le] at path
    exact (congrArg _ path.symm).trans (d.hd.good.solves.charts.psi_phi _)

omit hz

lemma matched (hx : x ∈ d.p.image ∩ r.collar) :
    r.y j x ∈ interior j.arena ∩ interior ((B).tube j.G j.w) ∧
    ((B).phase ∘ r.y j =ᶠ[𝓝 x] d.p.lab 0) ∧
    (r.y j x ∈ j.lines → d.p.margin x d.launch.δ) := by
  obtain ⟨z, hz, tag⟩ := d.tag hx.1
  have H := d.atlas
  have high : 0.5 < rad x := by linarith [hx.2.1, H.width, H.lo]
  obtain ⟨ht, path⟩ := d.L.inner H tag high.le
  have core := H.collar_core hx.2
  rw [← path] at core
  have hi := d.before_exit hz ht core
  obtain ⟨time, e⟩ := d.reads hz tag high.le hi
  rw [e]
  refine ⟨⟨d.in_arena hz (Ioo_subset_Icc_self time) core, d.punct hz time⟩, ?_, fun m =>
    d.launch.margin (d.center_of_lines hz time m ▸ tag)⟩
  -- Around x we needn't still be in the collar, but are still in beam duration.
  have ct := (continuous_apply 0).continuousAt.comp
    (H.reg_back _ (H.collar_backSet hx.2)).continuousAt
  filter_upwards [ct.eventually (gt_mem_nhds hi),
    continuous_rad.continuousAt.eventually (lt_mem_nhds high),
    (d.L.opened H).mem_nhds ⟨_, tag⟩,
    (d.L.tendsto H tag).eventually ((d.L.small_open i).mem_nhds hz)] with y hi' hr hok hz'
  obtain ⟨time', e'⟩ := d.reads hz' (d.L.ok_tag hok) hr.le hi'
  rw [Function.comp_apply, e', Beam.phase,
    (d.hv.beam i).dec_fire (d.labels hz') time'.2.le (d.no_vertex time'), lab_time]
  rfl

lemma reverse (hx : x ∈ r.collar) (hy : r.y j x ∈ (B).tube j.G 0) :
    d.L.Tag r x d.o := by
  have H := d.atlas
  let t := r.y j x 0
  obtain ⟨ht, w, hw, he⟩ := hy
  rw [dist_le_zero.mp hw.2, ← d.center] at he
  have path : d.L.path .future d.o t = r.back x := by
    rw [← d.phi d.small_o ht, align, he]
    exact d.hd.good.solves.charts.phi_psi _
  have hb := H.collar_backSet hx
  have h := d.forward d.small_o ht (by rw [path]; exact H.maps_back hb)
  have ts := d.span d.small_o ⟨h.le, ht⟩
  have hg := d.L.futureTag H ts (by
    rw [path, H.ρ_back hb]; unfold Rim.B; linarith [hx.2, H.width])
  rwa [path, H.out_back' hb] at hg

/-! ### Disjointness

If two pipes meet after a shift, chronology forces the vertex times
(after shifting the first by the corresponding inner echo; outer shift
by m periods corresponds to inner shift by -m) to be identical.
Then use time slots in the venue.
-/

include hz in
lemma vertices : d.L.src z ∈ j.vertices (32 * j.w) := by
  rw [d.src hz]
  exact Job.pos_vertices (d.dist_tv hz)

lemma separate {l} (e : Rig v R k l r)
    (m : ℤ) (dx : x ∈ d.p.image) (ex : j.echo m x ∈ e.p.image) : i = l ∧ m = 0 := by
  obtain ⟨z, hz, hx⟩ := d.tag dx
  obtain ⟨w, hw, hy⟩ := e.tag ex
  obtain ⟨ha, hb⟩ := d.L.separate d.atlas (-m) hx (by simpa [echo, Job.echo] using hy :
    e.L.Tag r _ w)
  have hn := (j.echo_vertices (-m)).mpr (d.vertices hz)
  have hm := e.vertices hw
  have ht := le_antisymm (not_lt.mp (mt (d.hv.ch _ hm _ hn) hb))
    (not_lt.mp (mt (d.hv.ch _ hn _ hm) ha))
  rw [j.echo_time] at ht
  simp only [Line.src, vertex, X.cons_zero] at ht
  obtain ⟨h, h0⟩ := d.hv.isolated_times d.hv.toSeams (n := -m) (d.slot hz)
    (by rw [ht]; exact e.slot hw)
  exact ⟨h, neg_eq_zero.mp h0⟩

end Rig

lemma y_echo (hd : j.root.Deck j.D) {r : Rim} (H : r.Atlas j.root) (m : ℤ) (x) :
    r.y j (j.echo m x) = j.echo (-m) (r.y j x) := by
  have h : j.echo m x = echo .outer ((-m : ℤ) * j.root.L) x := by simp [echo, Job.echo]
  rw [h, Rim.y, Function.comp_apply, Line.back_echo H]
  exact hd.good.solves.charts.psi_shift (-m) _

variable [c.Ready] {r : Rim}

/-! ### Assembly -/

lemma assemble (hd : j.root.Deck j.D) (H : r.Atlas j.root) (b : ∀ i, Rig v R k i r)
    {D ε : ℝ} {n : ℕ} (hk : ↑n ≤ k)
    (rate : ∀ i, ∀ᶠ f : ℝ in atTop,
      Short n ((b i).p.cut (D * Real.log f)) (f ^ ε) (j.root.H .outer)) :
    Pipes n D ε j r (fun i => (b i).p) where
  good i := (b i).launch.good hk
  returns i x hx := ((b i).matched hx).1
  phase i x hx := ((b i).matched hx).2.1
  margin i := ⟨_, (b i).launch.pos, fun x hx => ((b i).matched hx).2.2⟩
  isolated i l m _ := (b i).separate (b l) m
  bounds K i := (tendsto_atTop.mpr K.large).eventually (rate i)
  cover x hx hr hy := by
    obtain ⟨i, m, h⟩ := hy
    refine ⟨i, m, ?_⟩
    have e : rad (j.echo m x) = rad x := by simp [rad, Job.echo]
    rw [← y_echo hd H] at h
    have col : j.echo m x ∈ r.collar := by change rad _ ∈ Icc _ _; rw [e]; exact hx
    exact (b i).launch.enters ((b i).reverse col h) (b i).launch.center
      (by linarith [H.width]) (by linarith [hx.1, H.width, H.lo])

lemma rigs (hd : j.root.Deck j.D) (hv : v.Central R)
    (hk : 1 ≤ k) (hr : Good (k + 1) j.root.G)
    (H : r.Atlas j.root) (i : j.Id) (fit : Fit r i) :
    Nonempty (Rig v R k i r) := by
  obtain ⟨a, ha, e⟩ := hv.line i
  let o := (j.beam i).o
  let b := stereoBest (X.tail o)
  let L : Line j.root R k := ⟨hk, hr, hv.lobby.cone, b, a, ha⟩
  let z := X.cons (o 0) (stereo b (X.tail o))
  have hz : L.label z = o := by
    simp [Line.label, Line.dir, L, z, b, o, unstereo_stereo (stereoBest_mem (hv.beam i).center)]
  have zs : z ∈ L.small i := by
    apply Metric.mem_ball.mpr
    rw [hz, dist_self]
    exact half_pos hv.pos
  obtain ⟨l, hl⟩ := L.launch H ((L.small_open i).mem_nhds zs)
  exact ⟨⟨hv, hd, L, z, hz, e, fit, l, hl⟩⟩

lemma high (hd : j.root.Deck j.D) (hv : v.Central R) (hk : k ≤ Aug.mid c) :
    Good k j.root.G :=
  let g := hv.lobby.cone.good
  { g with
    good := fun s x hx =>
      ⟨cAt_tensor_iff.mpr ((hd.good.mid s x hx).lower hk), (g.good s x hx).eventually_temporal⟩ }

end Plumbing

open Plumbing

-- end internal

public theorem pipes (n : ℕ) (hn : 1 ≤ n) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ {c : Source.Config} [c.Ready], r₀ ≤ c.r →
    ∀ {j : Job c} {v : j.Venue} {R : ℝ}, j.root.Deck j.D → v.Central R →
    ∃ η > 0, ∀ {r : Rim}, r.Good j.root.L (j.root.G .inner) (j.root.H .inner) →
      r.Close (j.root.H .inner) η →
      ∃ p, Pipes n D ε j r p := /-impl-/ by
  obtain ⟨r₀, g⟩ := growth n hn hε hD
  refine ⟨max r₀ (2 * (n + 2)), ?_⟩
  intro c _ hc j v R hd hv
  obtain ⟨hc0, hc1⟩ := max_le_iff.mp hc
  have mid : n + 1 + 1 ≤ Aug.mid c := by unfold Aug.mid; omega
  obtain ⟨η, hη, fits⟩ := fits hd hv
  refine ⟨η, hη, ?_⟩
  intro r good close
  have H : r.Atlas j.root := ⟨good, hd.good⟩
  let b i := (rigs hd hv (k := (n : ℕ∞) + 1) le_add_self
    (high hd hv (by exact_mod_cast mid)) H i (fits _ close i)).some
  exact ⟨_, assemble hd H b le_self_add (fun i => g hc0 (b i).launch)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
