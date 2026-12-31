module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.DenseAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.PaintDensity
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Through
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Tactic.ScopedNS

/-!
# Twin tie (`PairAPI`)

1. **First to the seam**. Minimize gap among signals from the eternal past.
   Along the chamber dial the winning colors are closed (§1); tune for a tie.
   Only after this step will we descend to an attachment.
2. **Collision** (independent Lorentz argument). Suppose signals from two
   incomparable points arrive together on a spacelike slice. Then the set
   of points on the slice reachable from at least one of them can't have
   first-order one-sided support there.
3. **Transfer** through an attachment to the gate, using `Course`: gate
   arrivals can be colored by passage through the two windows; the tied
   colors again win by exact seam price transport. At an overlap both colors
   furnish illumination; thus no first-order one-sided support by §2.

No isolation assumption on minimizers (there might even be a continuum of
winners). This is for the *reference* stage; we don't demand any exact tie
by label after perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin

set_option autoImplicit false
noncomputable section

section
open SmoothBranching SmoothBranching.Extensions

/-! ## 1. First to the seam -/

namespace Dial

open _root_.Filter _root_.Set SmoothBranching.World SmoothBranching.Middle SmoothBranching.Attach.Beacon Paint SmoothBranching.Geometry
open SmoothBranching.Lor (ofSlice PathTheory)
open scoped Topology Matrix.Norms.Elementwise

/-! ### Tie criterion at seam -/

/-- One of the two windows (using its closure for compactness). -/
def flag (t : ℝ) : Bool → Set (V 4)
  | false => {y | y 0 = t ∧ 0.01 ≤ sp y 2}
  | true => {y | y 0 = t ∧ sp y 2 ≤ -0.01}

/-- Seam tie witnesses. -/
structure Finish (G : Met) (T : ℝ) (H : V 3 → ℝ) (a t cost : ℝ) : Prop where
  setup : Setup G rim stop
  start {x} : x ∈ floorSet G → tx 0 x ∈ room ∧ 0.135 ≤ rad x
  band : cost ∈ Icc (-(a / 8)) (a / 8)
  lower {x y} : x ∈ floorSet G → (ofSlice G).Causal room (tx 0 x) y → y 0 = T →
    cost ≤ gap H y ∧ ∃ b, ∃ m ∈ flag t b,
      (ofSlice G).Causal room (tx 0 x) m ∧ (ofSlice G).Causal room m y
  upper (b) : ∃ x ∈ floorSet G, ∃ m ∈ flag t b, ∃ y,
    (ofSlice G).Causal room (tx 0 x) m ∧ (ofSlice G).Causal room m y ∧
    y 0 = T ∧ gap H y = cost

lemma closed_flag (t : ℝ) (b) : IsClosed (flag t b) := by
  have c := (continuous_apply (2 : Fin 3)).comp (continuous_sp (n := 3))
  have k : IsClosed {y : V 4 | y 0 = t} := isClosed_eq (continuous_apply 0) continuous_const
  cases b
  · exact k.inter (isClosed_le continuous_const c)
  · exact k.inter (isClosed_le c continuous_const)

lemma no_flag {t m} (n : m ∈ flag t false) (s : m ∈ flag t true) : False :=
  (by norm_num : ¬ ((0.01 : ℝ) ≤ -0.01)) (n.2.trans s.2)

lemma flag_time {t b m} (h : m ∈ flag t b) : m 0 = t := by
  cases b <;> exact h.1

lemma floor_subset {g g' : Met} (h : EqOn g g' eCoords) :
    floorSet g ⊆ floorSet g' := by
  intro x hx t ht
  obtain ⟨p, hp, c⟩ := hx t ht
  refine ⟨p, hp, c.change ?_⟩
  intro y hy v hv
  change (Cone.ofSlice (g' y)).causal v
  rw [← h hy]
  exact hv

lemma floor_eq {g g' : Met} (h : EqOn g g' eCoords) : floorSet g = floorSet g' :=
  (floor_subset h).antisymm (floor_subset h.symm)

/-! ### Runner compactness -/

/-- (dial, floor source, window passage, seam arrival). -/
abbrev Ticket := unitInterval × V 3 × V 4 × V 4

abbrev Ticket.dial (p : Ticket) := p.1
abbrev Ticket.src (p : Ticket) := p.2.1
abbrev Ticket.via (p : Ticket) := p.2.2.1
abbrev Ticket.dest (p : Ticket) := p.2.2.2

structure Runs (g : unitInterval → Met) (t T : ℝ) (p : Ticket) : Prop where
  start : p.src ∈ floorSet (g 0)
  half : p.via 0 = t
  seam : p.dest 0 = T
  left : (ofSlice (g p.dial)).Causal room (tx 0 p.src) p.via
  right : (ofSlice (g p.dial)).Causal room p.via p.dest

structure Wins (g : unitInterval → Met) (H : V 3 → ℝ) (t T : ℝ) (p : Ticket) : Prop
    extends Runs g t T p where
  beats {x y} : x ∈ floorSet (g 0) → (ofSlice (g p.dial)).Causal room (tx 0 x) y →
    y 0 = T → gap H p.dest ≤ gap H y

variable {g : unitInterval → Met} {t T a : ℝ} {H : V 3 → ℝ} {d : unitInterval} {p : Ticket}
  (h : Dial g T H a t)
include h

lemma setup (d) : Setup (g d) rim stop := by
  obtain ⟨_, _, _, _, _, r⟩ := h.lights d
  exact r.tube

lemma good (d) : (ofSlice (g d)).GoodOn room :=
  regular_good (h.setup d).regular

lemma gap_ct {y} (hy : y ∈ room) : ContinuousAt (gap H) y :=
  let ne := rad_pos_iff.mp ((by norm_num [rim] : 0 < rim).trans_le hy.1)
  (continuous_rad.comp continuous_sp).continuousAt.sub
    ((h.height _ ne).comp continuous_sp.continuousAt)

lemma limit [TubeAPI] {ι : Type} {l : Filter ι} [l.NeBot] {D : ι → unitInterval}
    {x y : V 4} {X Y : ι → V 4} (hd : Tendsto D l (𝓝 d))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (ev : ∀ᶠ i in l, (ofSlice (g (D i))).Causal room (X i) (Y i)) :
    (ofSlice (g d)).Causal room x y := by
  have c := ((h.cont d).reindex hd).tendstoLocallyUniformlyOn
  have k := (h.setup d).causal_limit (G := fun i => g (D i)) (l := l) (x := X) (y := Y)
    (p := x) (q := y) isClosed_univ
  rw [tube_univ] at k
  exact k c (.of_forall fun i => h.setup (D i)) ev hx hy

lemma runs_cp [TubeAPI] [CompactAPI] :
    IsCompact {p | Runs g t T p} := by
  have fc := CompactAPI.floor_cp (h.setup 0)
  have st (u : ℝ) := isCompact_tube (a := rim) (b := stop) (isCompact_singleton (x := u))
  have k := (isCompact_univ (X := unitInterval)).prod (fc.prod ((st t).prod (st T)))
  refine k.of_isClosed_subset (isClosed_iff_forall_filter.mpr ?_) ?_
  · intro p l _ hm ht
    have ev : ∀ᶠ q in l, Runs g t T q := le_principal_iff.mp hm
    have lim : Tendsto id l (𝓝 p) := tendsto_id'.mpr ht
    have dlim := lim.fst_nhds
    have xlim := lim.snd_nhds.fst_nhds
    have mlim := lim.snd_nhds.snd_nhds.fst_nhds
    have ylim := lim.snd_nhds.snd_nhds.snd_nhds
    have ct : Continuous (tx (n := 3) 0) := continuous_const.tx continuous_id
    exact
      { start := fc.isClosed.mem_of_tendsto xlim (ev.mono fun _ hp => hp.start)
        half := isClosed_singleton.mem_of_tendsto (tendsto_pi_nhds.mp mlim 0)
          (ev.mono fun _ hp => hp.half)
        seam := isClosed_singleton.mem_of_tendsto (tendsto_pi_nhds.mp ylim 0)
          (ev.mono fun _ hp => hp.seam)
        left := h.limit dlim ((ct.tendsto _).comp xlim) mlim (ev.mono fun _ hp => hp.left)
        right := h.limit dlim mlim ylim (ev.mono fun _ hp => hp.right) }
  · intro p hp
    change Runs g t T p at hp
    exact ⟨trivial, hp.start, ⟨hp.half, hp.left.right_mem⟩, hp.seam, hp.right.right_mem⟩

lemma ticket {x y} (hx : x ∈ floorSet (g 0))
    (c : (ofSlice (g d)).Causal room (tx 0 x) y) (e : y 0 = T) :
    ∃ m, Runs g t T (d, x, m, y) := by
  obtain ⟨m, hm, l, r⟩ := Signal.intermediate_causal c
    (continuous_apply (0 : Fin 4)).continuousOn ⟨h.time.1.le, e.symm ▸ h.time.2.le⟩
  exact ⟨m, hx, hm, e, l, r⟩

/-! ### Bounds from the beams -/

lemma interior_seam (y) (lo : -(a / 8) ≤ gap H y) (hi : gap H y ≤ a / 8) :
    room ∈ 𝓝 y := by
  obtain ⟨l, u⟩ := h.range _ (rad_angle (sp y))
  unfold gap at lo hi
  apply ((continuous_rad.comp continuous_sp).tendsto y) (Icc_mem_nhds _ _)
  · show rim < rad (sp y)
    unfold rim
    linarith only [l, lo, h.aperture.2]
  · show rad (sp y) < stop
    unfold stop
    linarith only [u, hi, h.aperture.2]

lemma post_point : ∃ y ∈ room, y 0 = T ∧ gap H y = a / 8 := by
  let x := angle 0
  have u : rad x = 1 := rad_angle _
  let r := H x + a / 8
  have s : 0 < a / 8 := div_pos h.aperture.1 (by norm_num)
  have pos : 0 < r := add_pos (lt_trans (by norm_num) (h.range _ u).1) s
  let y := tx T (r • x)
  have e : gap H y = a / 8 := by
    unfold y gap
    rw [sp_tx, rad_smul, abs_of_pos pos, u, mul_one, angle_smul pos, angle_eq u]
    exact add_sub_cancel_left _ _
  exact ⟨y, mem_of_mem_nhds
    (h.interior_seam y ((neg_lt_self s).le.trans e.ge) e.le), rfl, e⟩

/-- Arrivals from the eternal past obey the `Shines` exclusion tests:
they can be reached even from the distant test times. -/
lemma safe (d) {x} (hx : x ∈ floorSet (g d)) :
    (tx 0 x ∈ room ∧ 0.135 ≤ rad x) ∧
    ∀ {y}, (ofSlice (g d)).Causal room (tx 0 x) y → y 0 = T →
      -(a / 8) ≤ gap H y := by
  obtain ⟨P, _, _, m, _, r⟩ := h.lights d
  obtain ⟨k, b, hk⟩ := (r.beam.and (eventually_gt_atTop 0)).exists
  have hneg : -(k : ℝ) * P < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hk)) r.period
  obtain ⟨p, e, c⟩ := hx _ hneg
  have c' := c.mono (show eCoords ⊆ room from fun _ hp => hp.2)
  refine ⟨⟨c'.right_mem, ?_⟩, fun {_} a ey => ?_⟩
  · simpa only [sp_tx] using (b.early c' e rfl).le
  · exact (neg_le_neg r.margin.2.le).trans (b.exclude (c'.trans a) e ey).le

variable [PathTheory] [ReachAPI]

/-- Conversely a post point can be reached from launch at the test times,
hence is reachable from the floor set. -/
lemma benchmark (d) : ∃ x ∈ floorSet (g 0), ∃ y,
    (ofSlice (g d)).Causal room (tx 0 x) y ∧ y 0 = T ∧ gap H y = a / 8 := by
  obtain ⟨y, hy, e, price⟩ := h.post_point
  have pos : 0 ≤ y 0 := e.symm ▸ (h.time.1.trans h.time.2).le
  rw [← floor_eq (h.early d)]
  obtain ⟨P, _, _, _, _, r⟩ := h.lights d
  have eternal (D : ℝ) : ∃ p, p 0 < D ∧ (ofSlice (g d)).Causal room p y := by
    have big := (tendsto_natCast_atTop_atTop.atTop_mul_const r.period).eventually
      (eventually_gt_atTop (-D))
    obtain ⟨k, b, hk⟩ := (r.beam.and big).exists
    have c := b.post hy (by rw [e]; exact ⟨sub_le_self _ r.width.le, le_rfl⟩) price.ge
    refine ⟨_, ?_, c.causal (h.good d)⟩
    show -(k : ℝ) * P < D
    rw [neg_mul]; exact neg_lt.mp hk
  obtain ⟨x, hx, c⟩ := Paint.eternal_floor (h.setup d) pos eternal
  exact ⟨x, hx, y, c, e, price⟩

lemma band (w : Wins g H t T p) :
    gap H p.dest ∈ Icc (-(a / 8)) (a / 8) := by
  have s := h.safe p.dial ((floor_eq (h.early p.dial)).symm ▸ w.start)
  obtain ⟨x, hx, y, c, e, price⟩ := h.benchmark p.dial
  exact ⟨s.2 (w.left.trans w.right) w.seam, (w.beats hx c e).trans price.le⟩

/-! ### Existence and no upward jumps -/

variable [TubeAPI]

lemma winner [CompactAPI] (d) :
    ∃ p, Wins g H t T p ∧ p.dial = d := by
  let K := {p | Runs g t T p} ∩ {p | p.dial = d}
  have k : IsCompact K :=
    h.runs_cp.inter_right (isClosed_eq continuous_fst continuous_const)
  have ct : ContinuousOn (fun p => gap H p.dest) K := by
    intro p hp
    have r : Runs g t T p := hp.1
    exact ((h.gap_ct r.right.right_mem).comp (x := p)
      continuous_snd.snd.snd.continuousAt).continuousWithinAt
  obtain ⟨x, hx, y, c, e, _⟩ := h.benchmark d
  obtain ⟨m, r⟩ := h.ticket hx c e
  obtain ⟨p, ⟨run, rfl⟩, mn⟩ := k.exists_isMinOn ⟨(d, x, m, y), r, rfl⟩ ct
  refine ⟨p, ⟨run, ?_⟩, rfl⟩
  intro x' y' hx' c' e'
  obtain ⟨m', r'⟩ := h.ticket hx' c' e'
  exact @mn (p.dial, x', m', y') ⟨r', rfl⟩

omit [ReachAPI] in
lemma perturb {x y} (c : (ofSlice (g d)).Causal room (tx 0 x) y)
    (e : y 0 = T) (i : room ∈ 𝓝 y) (V : Set (V 4)) (v : V ∈ 𝓝 y) :
    ∃ z ∈ V, z 0 = T ∧ (ofSlice (g d)).Chron room (tx 0 x) z := by
  have ne : tx 0 x ≠ y := by
    rintro rfl
    exact (h.time.1.trans h.time.2).ne e
  have push := (h.setup d).pushUp ordConnected_univ
  rw [tube_univ] at push
  rw [← e]
  exact Paint.slice_chron (h.good d) push (regular_temporal (h.setup d).regular) c ne i v

omit [ReachAPI] in
lemma persist {x y} (c : (ofSlice (g d)).Chron room x y) :
    ∀ᶠ i in 𝓝 d, (ofSlice (g i)).Causal room x y := by
  have k := (h.setup d).chron_limit ordConnected_univ (G := g) (l := 𝓝 d)
    (p := x) (q := y) (x := fun _ => x) (y := fun _ => y)
  rw [tube_univ] at k
  exact (k (h.cont d).tendstoLocallyUniformlyOn c tendsto_const_nhds tendsto_const_nhds).mono
    fun i e => (e c.left_mem c.right_mem).causal (h.good i)

variable [CompactAPI]

/-- A cheaper limiting arrival would also finish in the interior;
so there's even a cheaper *chronological* arrival, contradicting
nearby minimality by persistence. Thus winning is closed. -/
lemma wins_cp :
    IsCompact {p | Wins g H t T p} := by
  have runners := h.runs_cp
  apply runners.of_isClosed_subset (isClosed_iff_forall_filter.mpr _)
    (show {p | Wins g H t T p} ⊆ _ from fun _ w => Wins.toRuns w)
  intro p l _ hm ht
  have ev : ∀ᶠ q in l, Wins g H t T q := le_principal_iff.mp hm
  have lim : Tendsto id l (𝓝 p) := tendsto_id'.mpr ht
  have r : Runs g t T p :=
    runners.isClosed.mem_of_tendsto lim (ev.mono fun _ w => w.toRuns)
  have glim : Tendsto (fun q : Ticket => gap H q.dest) l (𝓝 (gap H p.dest)) :=
    (h.gap_ct r.right.right_mem).tendsto.comp lim.snd_nhds.snd_nhds.snd_nhds
  refine ⟨r, ?_⟩
  intro x y hx c e
  by_contra! cheap
  have high := le_of_tendsto glim (ev.mono fun _ w => (h.band w).2)
  have s := h.safe p.dial ((floor_eq (h.early p.dial)).symm ▸ hx)
  have i := h.interior_seam y (s.2 c e) (cheap.le.trans high)
  obtain ⟨z, hz, ez, cz⟩ := h.perturb c e i {z | gap H z < gap H p.dest}
    ((h.gap_ct c.right_mem) (gt_mem_nhds cheap))
  apply not_le_of_gt (show gap H z < _ from hz)
  refine le_of_tendsto glim ?_
  filter_upwards [ev, lim.fst_nhds.eventually (h.persist cz)] with q w cq
  exact w.beats hx cq ez

/-! ### Tie by connectedness -/

omit [ReachAPI] [PathTheory] [TubeAPI] [CompactAPI] in
lemma sign (r : Runs g t T p) :
    (p.via ∈ flag t false ∧ p.dial ≠ 1) ∨ (p.via ∈ flag t true ∧ p.dial ≠ 0) := by
  rcases h.split _ _ _ _ rfl r.half r.seam r.left r.right with a | a
  · exact .inl ⟨⟨r.half, a.1.le⟩, a.2⟩
  · exact .inr ⟨⟨r.half, a.1.le⟩, a.2⟩

lemma overlap :
    ∃ d, ∀ b, ∃ p, Wins g H t T p ∧ p.dial = d ∧ p.via ∈ flag t b := by
  let W b := Ticket.dial '' ({p | Wins g H t T p} ∩ {p | p.via ∈ flag t b})
  have closed b : IsClosed (W b) :=
    ((h.wins_cp.inter_right
      ((closed_flag t b).preimage continuous_snd.snd.fst)).image continuous_fst).isClosed
  have cover d : (d ∈ W false ∧ d ≠ 1) ∨ (d ∈ W true ∧ d ≠ 0) := by
    obtain ⟨p, w, rfl⟩ := h.winner d
    rcases h.sign w.toRuns with k | k
    · exact .inl ⟨⟨p, ⟨w, k.1⟩, rfl⟩, k.2⟩
    · exact .inr ⟨⟨p, ⟨w, k.1⟩, rfl⟩, k.2⟩
  obtain ⟨d, _, f, l⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    (W false) (W true) (closed _) (closed _)
    (fun d _ => (cover d).imp And.left And.left)
    ⟨0, trivial, ((cover 0).resolve_right fun k => k.2 rfl).1⟩
    ⟨1, trivial, ((cover 1).resolve_left fun k => k.2 rfl).1⟩
  refine ⟨d, fun b => ?_⟩
  obtain ⟨p, ⟨w, flag⟩, e⟩ : d ∈ W b := by cases b; exact f; exact l
  exact ⟨p, w, e, flag⟩

lemma finish :
    ∃ d cost, Finish (g d) T H a t cost := by
  obtain ⟨d, wo⟩ := h.overlap
  obtain ⟨p, w, rfl, _⟩ := wo false
  have f := floor_eq (h.early p.dial)
  refine ⟨p.dial, _, h.setup _, fun hx => (h.safe _ hx).1, h.band w, ?_, ?_⟩
  · intro x y hx c e
    rw [f] at hx
    refine ⟨w.beats hx c e, ?_⟩
    obtain ⟨m, r⟩ := h.ticket hx c e
    rcases h.sign r with k | k
    · exact ⟨false, m, k.1, r.left, r.right⟩
    · exact ⟨true, m, k.1, r.left, r.right⟩
  · intro b
    obtain ⟨q, u, e, k⟩ := wo b
    rw [f, ← e]
    refine ⟨_, u.start, _, k, _, u.left, u.right, u.seam, ?_⟩
    exact le_antisymm
      (u.beats w.start (by rw [e]; exact w.left.trans w.right) w.seam)
      (w.beats u.start (by rw [← e]; exact u.left.trans u.right) u.seam)

end Dial

/-!
## 2. Collision principle

Two signals arrive from incomparable sources at a common event.
Then points chronologically reachable from at least one source
project to both sides of **any** first-order hyperplane in a spacelike
slice through that event (form stated for a coordinate time slice;
slice coordinates can be reparameterized).

In the nontrivial case these are two distinct incoming rays.
Displacing the endpoint to first order by the difference of their
unit-time velocities gives a timelike shortcut for one ray; displacing
it oppositely gives one for the other. This also works under a small
perturbation, allowing us to avoid a prescribed hyperplane.

Application: overlap of colors supplies no exposed arrival.
-/

namespace Collision
open _root_.Filter _root_.Set SmoothBranching.Lor
open scoped Topology

variable {g : Lor (flat 4)} {U : Set (V 4)} {x y z v : V 4}

/-- Unit-time incoming velocity along a geodesic. -/
def Comes (g : Lor (flat 4)) (U : Set (V 4)) (x z v : V 4) : Prop :=
  g.causal z v ∧ v 0 = 1 ∧ ∃ r < 0, g.Lives U ⟨z, v⟩ r ∧ g.pos U ⟨z, v⟩ r = x

variable [GeoAPI]

lemma incoming [NormalAPI] (reg : g.Regular 2 U)
    (clock : ∀ v, g.causal z v → v ≠ 0 → 0 < v 0)
    (c : g.Causal U x z) (ne : x ≠ z) (no : ¬ g.Chron U x z) :
    ∃ v, Comes g U x z v := by
  obtain ⟨u, nu, cu, _, live, rfl⟩ := reg.exists_null c no ne
  let q := g.flow U ⟨x, u⟩ 1
  have h : g.causal q.base q.vec := (live.flow_causal_iff reg).mpr cu
  have p := clock _ h (live.flow_vec_ne_zero reg nu)
  let a := q.vec 0
  have e : a⁻¹ * -a = -1 := by rw [mul_neg, inv_mul_cancel₀ p.ne']
  have live' : g.Lives U q (a⁻¹ * -a) := e.symm ▸ live.back reg
  refine ⟨a⁻¹ • q.vec, Cone.causal.smul h (inv_pos.mpr p).le, inv_mul_cancel₀ p.ne',
    -a, neg_neg_of_pos p, live'.smul, ?_⟩
  show (g.flow U (a⁻¹ • q) (-a)).base = _
  rw [live'.flow_smul reg, e]
  exact congrArg Tangent.base (live.flow_back reg)

variable [PathTheory]

/-- If not timelike then on the same ray; trace back in affine
parameter to see the sources are comparable. -/
lemma time_sum (reg : g.Regular 2 U)
    (xy : ¬ g.Causal U x y) (yx : ¬ g.Causal U y x)
    {u} (hu : Comes g U x z u) (hv : Comes g U y z v) : g.time z (u + v) := by
  obtain ⟨cu, eu, r, _, lr, rfl⟩ := hu
  obtain ⟨cv, ev, s, _, ls, rfl⟩ := hv
  have gc := reg.good z lr.base_mem
  by_contra n
  have nu : u ≠ 0 := fun e => zero_ne_one (show (0 : V 4) 0 = 1 from e ▸ eu)
  obtain ⟨a, -, rfl⟩ := gc.eq_smul cu nu cv (gc.bil_zero_of_not_time_add cu cv n)
  rw [Pi.smul_apply, smul_eq_mul, eu, mul_one] at ev
  subst a
  rw [one_smul] at xy yx ls
  exact (le_total r s).elim (fun e => xy (reg.causal_pos cu lr ls e))
    (fun e => yx (reg.causal_pos cu ls lr e))

/-- First-order shortcut from two steps back on the incoming ray. -/
lemma shortcut [PushAPI] (reg : g.Regular 2 U) (hv : Comes g U x z v)
    {F : ℝ → V 4} {w : V 4} (e : F 0 = z) (d : HasDerivAt F w 0)
    (h : g.time z (w + (v + v))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g.Chron U x (F t) := by
  obtain ⟨cv, -, r, hr, live, rfl⟩ := hv
  let p : ℝ → V 4 := g.pos U ⟨z, v⟩
  have der : HasDerivAt p v 0 := by
    have h := live.zero.hasVelAt_pos reg
    rw [flow_zero, hasVelAt_flat_iff] at h
    exact h
  let s : ℝ → ℝ := fun t => -(t + t)
  have s0 : s 0 = 0 := neg_eq_zero.mpr (zero_add _)
  have ds := ((hasDerivAt_id' (0 : ℝ)).add (hasDerivAt_id' _)).neg
  have dd : HasDerivAt (p ∘ s) (-(v + v)) 0 := by
    have k := (show HasDerivAt p v (s 0) from s0.symm ▸ der).scomp 0 ds
    rwa [neg_smul, add_smul, one_smul] at k
  have e₀ : (p ∘ s) 0 = z := by rw [Function.comp_apply, s0]; exact pos_zero ..
  have cut := reg.toGoodOn.eventually_chron_of_hasVel
    (hasVelAt_flat_iff.mpr dd) (hasVelAt_flat_iff.mpr d)
    (e₀.trans e.symm) (by rw [e₀]; exact reg.isOpen.mem_nhds live.base_mem)
    (by rw [e₀, sub_neg_eq_add]; exact h)
  have slim : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have k : ContinuousAt s 0 := ds.continuousAt
    simpa only [s0] using k.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [cut, slim.eventually (le_mem_nhds hr),
    slim.eventually (live.zero.eventually_time reg)] with t c le lt
  exact (reg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).pushUp.right
    (reg.causal_pos cv live lt le) c

/-- There are arrivals on the positive side for the given functional
(testing along the given curves). -/
theorem collision [NormalAPI] [PushAPI] (reg : g.Regular 2 U)
    (clock : ∀ v, g.causal z v → v ≠ 0 → 0 < v 0)
    (xz : g.Causal U x z) (yz : g.Causal U y z)
    (xy : ¬ g.Causal U x y) (yx : ¬ g.Causal U y x)
    (F : V 3 → ℝ → V 4) (D : V 3 →L[ℝ] V 3)
    (surj : Function.Surjective D) (e : ∀ w, F w 0 = z)
    (der : ∀ w, HasDerivAt (F w) (tx 0 (D w)) 0)
    (ℓ : V 3 →L[ℝ] ℝ) (ne : ℓ ≠ 0) :
    ∃ w, 0 < ℓ w ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), g.Chron U x (F w t) ∨ g.Chron U y (F w t) := by
  -- If either arrival is chronological: just use openness.
  have sur : Function.Surjective ℓ := by
    apply LinearMap.surjective_of_ne_zero (f := ℓ.toLinearMap)
    exact fun h => ne (ContinuousLinearMap.ext fun w => DFunLike.congr_fun h w)
  obtain ⟨b, eb⟩ := sur 1
  have pos : 0 < ℓ b := eb.symm ▸ zero_lt_one
  have lim := (der b).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [e] at lim
  by_cases cx : g.Chron U x z
  · exact ⟨b, pos, (lim.eventually
      (cx.eventually_right reg.toGoodOn reg.isOpen)).mono fun _ => Or.inl⟩
  by_cases cy : g.Chron U y z
  · exact ⟨b, pos, (lim.eventually
      (cy.eventually_right reg.toGoodOn reg.isOpen)).mono fun _ => Or.inr⟩
  -- Distinct rays arrive; try the difference.
  obtain ⟨u, hu⟩ := incoming reg clock xz (by rintro rfl; exact yx yz) cx
  obtain ⟨v, hv⟩ := incoming reg clock yz (by rintro rfl; exact xy xz) cy
  have sum := time_sum reg xy yx hu hv
  obtain ⟨w, hw⟩ := surj (sp (v - u))
  have diff : tx 0 (D w) = v - u := by
    have et : (v - u) 0 = 0 := sub_eq_zero.mpr (hv.2.1.trans hu.2.1.symm)
    rw [hw, ← et, tx_sp]
  let E (p t) := tx 0 (D t) + (p + p)
  have ct p : Continuous (E p) :=
    (continuous_const.tx D.continuous).add continuous_const
  let A := {t | g.time z (E u t)} ∩ {t | g.time z (E v (-t))}
  have mem : w ∈ A := by
    have eu : E u w = u + v := by unfold E; rw [diff]; abel
    have ev : E v (-w) = u + v := by
      have df : tx 0 (D (-w)) = -(v - u) := by
        rw [← diff, map_neg, ← tx_neg, neg_zero]
      unfold E; rw [df]; abel
    show g.time z (E u w) ∧ g.time z (E v (-w))
    exact ⟨eu.symm ▸ sum, ev.symm ▸ sum⟩
  have op : IsOpen A :=
    let o := (reg.good z xz.right_mem).isOpen_time
    (o.preimage (ct u)).inter (o.preimage ((ct v).comp continuous_neg))
  -- Can also vary a bit, so not confined to {ℓ ≤ 0}.
  rcases lt_or_ge (ℓ w) 0 with lt | ge
  · refine ⟨-w, by rw [map_neg]; exact neg_pos.mpr lt, ?_⟩
    exact (shortcut reg hv (e _) (der _) mem.2).mono fun _ => Or.inr
  · have n := (ℓ.isOpenMap sur A op).mem_nhds (mem_image_of_mem ℓ mem)
    obtain ⟨_, lt, t, ht, rfl⟩ := ((frequently_gt_nhds (ℓ w)).and_eventually n).exists
    exact ⟨t, ge.trans_lt lt, (shortcut reg hu (e _) (der _) ht.1).mono fun _ => Or.inl⟩

end Collision

/-! ## 3. Transfer to gate -/

namespace Dial

open _root_.Filter _root_.Set SmoothBranching.World SmoothBranching.Middle SmoothBranching.Attach.Beacon Paint SmoothBranching.Geometry
open SmoothBranching.Lor (ofSlice PathTheory)
open scoped Topology Matrix.Norms.Elementwise
open SmoothBranching.Crease.Through

variable {G : Met} {T t a m : ℝ} {H : V 3 → ℝ} {B : Middle.Base}
  {S : Set (V 4)} {e : V 4 → V 4}
  (c : Course G T H a B S e) (f : Finish G T H a t m)

/-- Gate arrival via a reachable point in the indicated window. -/
def colors (G : Met) (B : Middle.Base) (S : Set (V 4)) (e : V 4 → V 4)
    (t : ℝ) (b : Bool) : Set (V 3) :=
  (fun p => B.Z p.2) '' {p : V 4 × V 3 | (p.1 ∈ reach G B B.gm ∧
    p.1 ∈ S ∩ e ⁻¹' flag t b) ∧ (ofSlice B.gm).Causal B.hold p.1 (tx 1 p.2)}

lemma later {k q} (r : k ∈ reach G B B.gm) (p : (ofSlice B.gm).Causal B.hold k q) :
    q ∈ reach G B B.gm := by
  obtain ⟨x, hx, j⟩ := r
  exact ⟨x, hx, j.trans p⟩

lemma sub_color {b} : colors G B S e t b ⊆ gate G B B.gm := by
  rintro _ ⟨⟨k, z⟩, ⟨⟨r, _⟩, j⟩, rfl⟩
  exact ⟨z, later r j, rfl⟩

lemma label_dom (ok : B.Ok 1 10) {z} (hz : tx 1 z ∈ B.hold) :
    z ∈ B.region B.hi := (hold_tx.mp hz).2.trans_lt ok.gap

include c in
lemma compact (ok : B.Ok 1 10) (cp : IsCompact (reach G B B.gm))
    (cl : IsClosed {p : V 4 × V 4 | (ofSlice B.gm).Causal B.hold p.1 p.2}) (b) :
    IsCompact (colors G B S e t b) := by
  have flagCl := c.cont.preimage_isClosed_of_isClosed c.closed (closed_flag t b)
  have starts := (cp.isClosed.inter flagCl).preimage
    (continuous_fst (X := V 4) (Y := V 3))
  have ends := cl.preimage (continuous_fst.prodMk (continuous_const.tx continuous_snd)
    (f := Prod.fst) (g := fun p : V 4 × V 3 => tx 1 p.2))
  refine IsCompact.image_of_continuousOn
    ((cp.prod (cp.image continuous_sp)).of_isClosed_subset (starts.inter ends) ?_) ?_
  · rintro ⟨k, z⟩ ⟨⟨r, _⟩, j⟩
    exact ⟨r, _, later r j, sp_tx 1 z⟩
  · rintro ⟨k, z⟩ ⟨_, j⟩
    change (ofSlice B.gm).Causal B.hold k (tx 1 z) at j
    exact ((ok.mark.cd (label_dom ok j.right_mem)).continuousAt.comp (x := (k, z))
      continuous_snd.continuousAt).continuousWithinAt

section
include c f

/-- Every gate arrival factors through a seam arrival, by splitting
the path at the seam (`Course.split`); get a lower bound by seam
price and lift back via a window (`Course.via`). -/
lemma lower {ζ} (h : ζ ∈ gate G B B.gm) : m ≤ L ζ ∧ ζ ∈ ⋃ b, colors G B S e t b := by
  obtain ⟨z, ⟨x, hx, j⟩, rfl⟩ := h
  obtain ⟨hi, ei⟩ := c.start (f.start hx).1 (f.start hx).2
  obtain ⟨p, hp, tm, l, r, cost⟩ := c.split hi j
  rw [ei] at l
  obtain ⟨le, b, y, s, l', r'⟩ := f.lower hx l tm
  rw [← ei] at l'
  obtain ⟨k, hk, rfl, a, d⟩ := c.via hi hp l' r'
  refine ⟨le.trans (cost (f.band.1.trans le)), mem_iUnion.mpr ⟨b, ?_⟩⟩
  exact ⟨(k, z), ⟨⟨⟨x, hx, a⟩, hk, s⟩, d.trans r⟩, rfl⟩

/-- Conversely, transport price exactly to the gate from a winning
arrival (`Course.depart`). -/
lemma upper (b) : ∃ ζ ∈ colors G B S e t b, L ζ = m := by
  obtain ⟨x, hx, y, s, z, l, r, tm, cost⟩ := f.upper b
  obtain ⟨hi, ei⟩ := c.start (f.start hx).1 (f.start hx).2
  rw [← ei] at l
  obtain ⟨p, hp, rfl, z, d, le⟩ := c.depart hi (l.trans r) tm (by rw [cost]; exact f.band)
  obtain ⟨k, hk, rfl, a, q⟩ := c.via hi hp l r
  have col : B.Z z ∈ colors G B S e t b :=
    ⟨(k, z), ⟨⟨⟨x, hx, a⟩, hk, s⟩, q.trans d⟩, rfl⟩
  exact ⟨_, col, (le.trans cost.le).antisymm (lower c f (sub_color col)).1⟩

lemma same [PathTheory] (ht : t < T) {x y b d}
    (hx : x ∈ S ∩ e ⁻¹' flag t b) (hy : y ∈ S ∩ e ⁻¹' flag t d)
    (j : (ofSlice B.gm).Causal B.hold x y) : e x = e y := by
  have hxt : e x 0 = t := flag_time hx.2
  have hyt : e y 0 = t := flag_time hy.2
  have p := c.before hx.1 hy.1 (hyt.trans_lt ht) j
  by_contra ne
  have lt := p.temporal_lt (regular_good f.setup.regular) (regular_temporal f.setup.regular) ne
  exact lt.ne (hxt.trans hyt.symm)

end

/-! ### Displacements in gate labels -/

lemma inv_label {z} {Z : V 3 → V 3} (cd : ContDiffAt ℝ 1 Z z)
    (nd : (jacmat Z z).det ≠ 0) :
    ∃ (I : V 3 → V 3) (D : V 3 →L[ℝ] V 3), HasFDerivAt I D (Z z) ∧ Function.Surjective D ∧
      I (Z z) = z ∧ ∀ᶠ ζ in 𝓝 (Z z), Z (I ζ) = ζ := by
  obtain ⟨p, hz, rfl, ci⟩ := (cdAt_flat_iff.mpr cd).local_inverse' le_rfl nd
  change OpenPartialHomeomorph (V 3) (V 3) at p
  have df := (cd.differentiableAt (by decide)).hasFDerivAt
  have di := ((cdAt_flat_iff.mp ci).differentiableAt (by decide)).hasFDerivAt
  refine ⟨_, _, di, ?_, p.left_inv hz, p.symm.eventually_left_inverse (p.map_source hz)⟩
  have both := di.comp z df
  have eq := both.unique ((hasFDerivAt_id z).congr_of_eventuallyEq (p.eventually_left_inverse hz))
  exact fun v => ⟨_, DFunLike.congr_fun eq v⟩

lemma vary (ok : B.Ok 1 10) {z} (hz : z ∈ B.region B.last) :
    ∃ (D : V 3 →L[ℝ] V 3) (F : V 3 → ℝ → V 3), Function.Surjective D ∧
      ∀ v, F v 0 = z ∧ HasDerivAt (F v) (D v) 0 ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), tx 1 (F v s) ∈ B.hold ∧ B.Z (F v s) = B.Z z + s • v := by
  have label := ok.mark_at ok.lo_le ok.gap.le
  obtain ⟨I, D, di, sur, iz, inv⟩ :=
    inv_label ((label.cd hz).of_le (by decide)) (label.jac hz)
  let s (v : V 3) (r : ℝ) := B.Z z + r • v
  refine ⟨D, fun v => I ∘ s v, sur, fun v => ?_⟩
  have e : s v 0 = B.Z z := by unfold s; rw [zero_smul, add_zero]
  have ds : HasDerivAt (s v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (B.Z z)
  rw [← e] at di iz inv
  have d := di.comp_hasDerivAt 0 ds
  refine ⟨iz, d, ?_⟩
  have ev := (ok.region_open B.last).mem_nhds hz
  have iz' : (I ∘ s v) 0 = z := iz
  rw [← iz'] at ev
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [d.continuousAt.eventually ev, ds.continuousAt.eventually inv]
    with r hr ei
  exact ⟨hold_tx.mpr ⟨right_mem_Icc.mpr zero_le_one, le_of_lt hr⟩, ei⟩

/-! ### Collision -/

variable {U : Set (V 4)} {M : ℝ} (k : Kit B U B.gm M)

include k in
lemma catchJ {x y} (hx : x ∈ B.hold) (hy : y ∈ B.hold)
    (j : (ofSlice B.gm).Causal U x y) : (ofSlice B.gm).Causal B.hold x y :=
  j.restrict fun _ l r =>
    ⟨⟨hx.1.1.trans (l.temporal_le k.clock), (r.temporal_le k.clock).trans hy.1.2⟩, k.low r hy.2⟩

variable [Lor.GeoAPI] [PathTheory] [Lor.NormalAPI] [Lor.PushAPI]

include c f k in
lemma both (ht : t < T) {ζ} (n : ζ ∈ colors G B S e t false) (s : ζ ∈ colors G B S e t true)
    (low : L ζ < B.last) (ℓ : V 3 →L[ℝ] ℝ) (ne : ℓ ≠ 0) :
    ∃ v, 0 < ℓ v ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ζ + r • v ∈ gate G B B.gm := by
  -- Overlap gives two distinct windows.
  obtain ⟨⟨x, z⟩, ⟨⟨rx, fx⟩, xz⟩, rfl⟩ := n
  obtain ⟨⟨y, z'⟩, ⟨⟨ry, fy⟩, yz⟩, ez⟩ := s
  change (ofSlice B.gm).Causal B.hold x (tx 1 z) at xz
  change (ofSlice B.gm).Causal B.hold y (tx 1 z') at yz
  have dz := label_dom k.ok xz.right_mem
  obtain rfl : z = z' :=
    k.ok.mark.bij.injOn dz (label_dom k.ok yz.right_mem) ez.symm
  let g := ofSlice B.gm
  have diff : e x ≠ e y := by
    intro h
    have fn : e x ∈ flag t false := fx.2
    rw [h] at fn
    exact no_flag fn fy.2
  -- They must be incomparable, even working in the open enlargement U.
  have xy : ¬ g.Causal U x y := fun j => diff (same c f ht fx fy
    (catchJ k xz.left_mem yz.left_mem j))
  have yx : ¬ g.Causal U y x := fun j => diff (same c f ht fy fx
    (catchJ k yz.left_mem xz.left_mem j)).symm
  -- Apply collision there. Below the last label the resulting arrivals stay on deck.
  have reg : g.Regular 2 U :=
    Lor.regular_ofSlice (fun _ h => (k.reg _ h).sliced) k.openU
      fun _ h => (k.reg _ h).cd.contDiffWithinAt
  obtain ⟨D, F, sur, h⟩ := vary k.ok ((k.ok.lt_iff dz k.ok.lo_le).mpr low)
  have sl := (k.reg _ (k.sub xz.right_mem)).sliced
  obtain ⟨v, pos, ev⟩ := Collision.collision reg (fun _ => sl.causal_pos)
    (xz.mono k.sub) (yz.mono k.sub) xy yx (fun w r => tx 1 (F w r)) D sur
    (fun w => congrArg (tx 1) (h w).1)
    (fun w => (hasDerivAt_const _ _).tx (h w).2.1) ℓ ne
  refine ⟨v, pos, ?_⟩
  filter_upwards [ev, (h v).2.2] with r go vr
  refine ⟨F v r, ?_, vr.2⟩
  rcases go with j | j
  · exact later rx (catchJ k xz.left_mem vr.1 (j.causal k.good))
  · exact later ry (catchJ k yz.left_mem vr.1 (j.causal k.good))

/-! ### Paired attachment -/

variable [CompactAPI] [Middle.ReferenceAPI]

include f in
lemma colored (ht : t < T) (ha : 0 < a) : Colored G T H a := by
  intro B j μ g' hj ok tail he route
  obtain ⟨S, e, c⟩ := route
  have ok₀ := ok.of_le hj (by decide)
  obtain ⟨_, _, k⟩ := of_ref ok₀ tail
  have eq : gate g' B B.gm = gate G B B.gm := by
    unfold gate reach
    rw [floor_eq he]
  rw [eq]
  have cheap : m < B.last := by
    rw [c.last]
    exact f.band.2.trans_lt (div_lt_div_of_pos_left ha (by norm_num) (by norm_num))
  exact ⟨colors G B S e t, {
    compact := compact c ok₀ (CompactAPI.reach_cp (CompactAPI.floor_cp f.setup) ok₀ tail)
      (CompactAPI.causal_closed ok₀ tail)
    cover := (iUnion_subset fun _ => sub_color).antisymm' (fun _ h => (lower c f h).2)
    tie := ⟨m, cheap, fun _ h => (lower c f h).1, upper c f⟩
    both := both c f k ht
  }⟩

public theorem pair [TubeAPI] [ReachAPI] : PairAPI where
  dial h := by
    obtain ⟨d, _, f⟩ := h.finish
    exact ⟨d, colored f h.time.2 h.aperture.1⟩

end Dial
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Twin.Dial.pair

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin
