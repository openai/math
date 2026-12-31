module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track.Tracks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelWidth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Availability of local optical passages, also through the source

Public API at end.
Assemble local passages using `Scope` (backward shooting) and
`Width` (conormal estimates). To use them find:
* a `Patch` adapted to the local play (`Stage`);
* `Anchor`, a transverse phase space datum at the event of interest.
  For a crossing launch just before it.

Patches use the deck's geometric/regularity data. For crossings,
place the patch in the cove; take an ordinary smooth extension
from below and the actual rough metric. The time component of
the covector being nonzero implies barrier transversality at the
axis by alignment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

-- begin internal

open scoped Accelerate FastAdditive

section
namespace Pinned.Track
open scoped Source.Config
open Aug Focus ER Wedge Set Filter Topology

open Source (Config)

variable {c : Config} {p : Play c} {D : Drum}
variable {P : Patch} {S : Scope P} {cross : Bool} {K : Scale} {r : Burst}
variable {U : Set Finger} {I : Set ℝ}

structure Patch.Damp (P : Patch) (D : Drum) : Prop where
  cove : P.D ⊆ D.cove D.tail
  low (x : X 4) : x ∈ P.low → D.v x ≤ D.lo (D.θ x)
  tail (x) : x ∈ P.tail → x ∈ D.strip ∧ P.rad x = D.ρ x
  wt : P.wt = X.cons 0 (Wedge.wt D.b)
  exit {x} : x ∈ P.D → 0 < P.u x → x ∉ D.wedge

/-- Dry or crossing patch adapted to the play. -/
structure Stage (P : Patch) (p : Play c) (D : Drum) (cross : Bool) : Prop where
  actual : glass p = P.g
  depth : 1 ≤ depth c
  order : Pinned.depth c + 2 ≤ P.m
  arena : P.wet ⊆ interior D.wedge ∩ D.punct
  cut (x) : x ∈ P.D → (cross = true → x ∈ interior D.wedge) → x ∈ P.wet
  dry : cross = false → P.Dry
  apart : cross = false → ∃ c > 0, ∀ x ∈ P.D, c ≤ ‖D.rel x‖
  damp : cross = true → P.Damp D

lemma Stage.mat (h : Stage P p D cross) (x) :
    principal p x = (Wave.wpOf (P.g x)).ell := by
  rw [← h.actual]; rfl

lemma area_open (h : IsOpen I) : IsOpen (area D I cross) := by
  refine (h.preimage (continuous_apply 0)).inter ?_
  cases cross
  · simp only [Bool.false_eq_true, IsEmpty.forall_iff]
    exact isOpen_univ
  · simp only [forall_const]
    exact isOpen_interior

variable {T : ℋ (Trip S)}

def ride (T : ℋ (Trip S)) (cross : Bool) : Ride := ⟨way T cross, T.dark, T.A.phase⟩

lemma stamp [Cur] {y : Base} (h : T.Safe) (hy : y ∈ T.core) :
    (ride T cross).dψ y = T.A.stamp y := by
  ext j
  exact (h.paths.atPt hy).phase_pd _

lemma finger_eq [Cur] {y : Base} (h : T.Safe) (hy : y ∈ T.core) :
    (y.2, (ride T cross).dψ y) = touch P.g (T.a, T.A.endpt y) :=
  Prod.ext rfl (stamp h hy)

lemma bend [Cur] (st : Stage P p D cross) (h : T.Safe) :
    EqOn ((ride T cross).bend (principal p)) T.A.b T.core := by
  intro y hy
  rw [Ride.bend, st.mat, stamp h hy]
  exact (bat_eq (h.flies hy)).symm

namespace Way
variable (s : Way T cross)
include s

lemma bounds : ∃ C : ℝ, Ev (∀ y ∈ T.wide, ‖y‖ ≤ C) := by
  obtain ⟨C, hC⟩ := (S.compact.image continuous_snd.fst).isBounded.exists_norm_le
  refine ⟨C, s.safe.mono ?_⟩
  exact fun h y hy => hC y ⟨_, h.reg hy, rfl⟩

/-- Build a valid passage for a burst out of a valid trip. -/
lemma pass (st : Stage P p D cross)
    (hp : Ev (T.a.2 = r.p)) (hj : Ev (T.J = tsupport r.a))
    (op : IsOpen I) (hi : Ev (T.I = I)) :
    (ride T cross).Pass K p D r (area D I cross) cross := by
  obtain ⟨C, hC⟩ := s.bounds
  have bend' := s.safe.mono fun h => bend st h
  refine
    { toValid := s.valid
      area_open := area_open op
      bounded := ⟨C, ?_⟩
      dark := s.safe.mono fun h => h.dark_open
      fit := ?_
      safe := ?_
      room := ⟨1, zero_lt_one, ?_⟩
      door := ⟨_, S.pos, ?_⟩
      split := s.split_phase st.order
      null := ?_
      plane := ?_
      phase := s.transport (by linarith only [st.depth]) (by linarith only [st.order]) bend'
      amplitude := s.transport st.depth (by linarith only [st.order]) bend'
      arena := Ev.all (fun _ hy => st.arena hy.2)
      dry := ?_
      damp := ?_ }
  · evt [s.safe, hC] with h hC
    exact fun y hy => hC y (h.sub hy)
  · evt [s.safe, hj] with h hj
    rw [← hj]; exact fun _ hx => h.fit hx
  · evt [s.safe, hi] with h hi
    intro y hy ha
    have hf := h.closure hy (hi.symm ▸ ha.1)
    exact ⟨hf, st.cut _ (h.mem hf) ha.2⟩
  · evt [s.safe] with h
    intro x hx
    cases cross
    · exact ((s.dry rfl).rad _ (h.mem hx.1.1)).ge
    · exact (hx.2 (h.low (h.diag.mp hx.1))).elim
  · evt [s.safe, hp] with h hp
    intro x hx
    rw [Ride.door, bend st h hx, stamp h hx, ← hp]
    exact S.hatch (h.act hx.1)
  · evt [s.safe] with h
    intro y hy
    rw [st.mat, stamp h hy]
    exact null (h.flies hy) _
  · evt [hp]
    intro x hx
    change T.A.a.2 ⬝ᵥ T.A.launch (start x) = _
    rw [Shot.launch_start, ← hp]; rfl
  · rintro rfl
    obtain ⟨d, hd, ha⟩ := st.apart rfl
    exact ⟨⟨d, hd, s.safe.mono fun h _ hy => ha _ (h.mem hy.1)⟩,
      s.safe.mono fun h _ hy => (st.dry rfl).rad _ (h.mem hy.1),
      Ev.all (fun _ _ => notMem_empty _)⟩
  · rintro rfl
    have d := st.damp rfl
    exact ⟨s.safe.mono fun h _ hy => d.cove (h.mem_wide hy),
      ⟨_, hC⟩, Ev.all fun _ _ => d.low _, Ev.all fun _ hy => d.tail _ (Trip.tail_mem hy),
      d.wt⟩

lemma core (hu : MapsTo (touch P.g) S.K U) :
    Ev (∀ y ∈ T.core, (y.2, (ride T cross).dψ y) ∈ U) := by
  evt [s.safe] with h
  intro y hy
  rw [finger_eq h hy]; exact hu (h.act hy.1)

end Way

variable {x : X 4} {a : Plane}

/-- Insert any burst aimed at the chosen launch. The bright points
of the ride will follow the desired ray in the limit. -/
lemma Window.leg (L : Window S) (st : Stage P p D cross)
    (hu : MapsTo (touch P.g) S.K U)
    (ha : a ∈ L.planes) (hx : x ∈ L.small) (hl : x ∈ P.low)
    (line : ℝ → Finger) (hs : line (x 0) = (x, a.2))
    (hp : ∀ t ∈ L.I, touch P.g (a, go P.g a x t) = line t) :
    Leg p D U L.I (x 0) line cross := by
  intro K r
  rw [hs]
  intro aimed A hA
  let b : ℋ Plane := (a.1, r.p)
  have cv : Cv b a := tendsto_const_nhds.prodMk_nhds aimed.freq
  let O := L.small ∩ P.low ∩ interior A
  have op : IsOpen O := (L.narrow.inter S.sound.open_low).inter isOpen_interior
  obtain ⟨N, hN, n, ns⟩ := exists_compact_subset op
    (show x ∈ O from ⟨⟨hx, hl⟩, mem_interior_iff_mem_nhds.mpr hA⟩)
  let T : ℋ (Trip S) := L.trip cross b O (tsupport r.a)
  have j : Ev (∀ y, y ∈ T.J → y ∈ N) := Ev.forall_iff.mpr fun y =>
    Ev.imp_iff.mpr fun hy => (aimed.pos y hy).eventually (mem_interior_iff_mem_nhds.mp n)
  have safe : Ev T.Safe := by
    have bp : Ev (b ∈ L.planes) := cv.eventually (L.op.eventually_mem ha)
    evt [bp, j]
    exact L.safe st.dry bp op (fun _ h => h.1.1) (fun _ h => h.1.2)
      (hN.of_isClosed_subset (isClosed_tsupport _) j) (fun _ h => ns (j _ h))
  have s : Way T cross := by
    refine ⟨safe, st.dry, ?_⟩
    rintro rfl
    exact safe.mono fun h => L.dry_core (st.dry rfl) h
  refine ⟨ride T cross, s.pass st (Ev.all rfl) (Ev.all rfl) L.session (Ev.all rfl),
    ⟨s.core hu, ?_⟩, safe.mono fun h _ hy => interior_subset (h.diag.mp hy).2⟩
  intro y hy
  have cl : Cv (T.A.launch y) x := aimed.pos _ (hy.mono fun h => Trip.Safe.lit h)
  refine ⟨?_, fun t ht ct => ?_⟩
  · simpa only [Shot.launch_time] using (tendsto_pi_nhds.mp cl 0)
  · have f := (L.fits ha (L.sub hx) ht).1
    have e : Cv (T.A.endpt y) (go P.g a x t) := by
      refine (go_cont f.1 (S.nonzero f.2) cv cl ct).congr' ?_
      change Ev (go P.g b (T.A.launch y) (tm y) = _)
      evt [safe, hy]
      exact (safe.paths.atPt hy.1).go_eq
    rw [← hp t ht]
    have c := touch_cont (v := (a, _)) (S.actual f.2).flies
    refine (c.tendsto.comp (cv.prodMk_nhds e)).congr' ?_
    change Ev (touch P.g (b, T.A.endpt y) = _)
    evt [safe, hy]
    exact (finger_eq safe hy.1).symm

/-! ## Nearby sessions -/

/-- Launch datum: scaling factor, time, ray state. -/
abbrev Node := ℝ × ℝ × Ph

namespace Node
variable (n : Node)

def event := Ray.event n.2.1 n.2.2
def point := W.of n.2.1 n.2.1 n.2.2
def plane (g : Metric) (n : Node) := here g n.1 n.point

@[local simp] lemma time : n.event 0 = n.2.1 := X.cons_zero _ n.2.2.1
lemma seed (hn : n.1 ≠ 0) (g : Metric) : seed (plane g n) n.event = n.point :=
  Prod.ext (Prod.ext n.time rfl) (here_p hn)

def line (g : Metric) (n : Node) := path g n.1 n.2.1 n.2.2

lemma start (g : Metric) : line g n n.2.1 = (n.event, (plane g n).2) := by
  rw [line, path, Ray.flow_self]; rfl

lemma touch (hn : n.1 ≠ 0) (g : Metric) (t : ℝ) :
    touch g (plane g n, go g (plane g n) n.event t) = line g n t := by
  rw [go, n.seed hn, step, point, W.tm_of, W.z_of]; rfl

lemma point_cont : Continuous point :=
  ofL.continuous.comp (continuous_snd.fst.prodMk continuous_snd)

lemma event_cont : Continuous event := point_cont.fst.snd

def shift (g : Metric) (n : Node) (t : ℝ) : Node :=
  (n.1, t, Ray.flow g 0 n.2.1 t n.2.2)

@[local simp] lemma self (g : Metric) : shift g n n.2.1 = n := by simp [shift]

end Node

namespace Window
variable (L : Window S) {n : Node}

/-- Launch datum fitting the window (might not be low yet). -/
structure Seat (n : Node) : Prop where
  plane : n.plane P.g ∈ L.planes
  event : n.event ∈ L.small
  scale : n.1 ≠ 0

namespace Seat
variable {L} (s : L.Seat n)
include s

lemma time : n.2.1 ∈ L.I := n.time ▸ L.time (L.sub s.event)

lemma session : Session L.I n.2.1 := ⟨L.session, L.interval, s.time⟩

lemma moves (t) (ht : t ∈ L.I) : Moves P.g n.point t := by
  rw [← n.seed s.scale P.g]; exact (L.fits s.plane (L.sub s.event) ht).1.1

lemma flows (t) (ht : t ∈ L.I) : Ray.Flows P.g 0 n.2.1 t n.2.2 := by
  simpa only [Moves, Node.point, W.tm_of, W.z_of] using s.moves t ht

lemma flies : Flies P.g n.point := s.moves _ s.time

lemma near : ∀ᶠ v in 𝓝 n, L.Seat v := by
  have c : ContinuousAt (Node.plane P.g) n :=
    here_cont s.flies continuousAt_fst Node.point_cont.continuousAt
  filter_upwards [c.eventually (L.op.eventually_mem s.plane),
    Node.event_cont.continuousAt.eventually (L.narrow.eventually_mem s.event),
    continuousAt_fst.eventually_ne s.scale] with v hv he h1
  exact ⟨hv, he, h1⟩

lemma tendsto : Tendsto (n.shift P.g) (𝓝 n.2.1) (𝓝 n) := by
  have c : ContinuousAt (n.shift P.g) n.2.1 :=
    continuousAt_const.prodMk (continuousAt_id.prodMk (s.flows _ s.time).hasDerivAt.continuousAt)
  simpa only [Node.self] using c.tendsto

lemma in_scope {t} (ht : t ∈ L.I) : (n.plane P.g, step P.g n.point t) ∈ S.K := by
  have h := (L.fits s.plane (L.sub s.event) ht).1.2
  rwa [go, n.seed s.scale] at h

omit s in
lemma eventShift (t) : (n.shift P.g t).event = (step P.g n.point t).1.2 := by
  rw [step, Node.point, W.tm_of, W.z_of]; rfl

lemma in_patch {t} (ht : t ∈ L.I) : (n.shift P.g t).event ∈ P.D := by
  rw [eventShift]
  exact S.mem (s.in_scope ht)

lemma increasing {f : X 4 → ℝ} (hf : ∀ x ∈ P.D, CAt 1 f x)
    (hp : ∀ {v}, v ∈ S.K → slope P.g f v.2 ∈ Icc S.c S.C) :
    StrictMonoOn (fun t => f (n.shift P.g t).event) L.I := by
  simp_rw [eventShift]
  exact (rise_step L.interval s.moves (fun _ => s.in_scope) hf hp).strict

lemma past (hl : P.l n.event ≤ 0) {t} (ht : t ∈ L.I) (lt : t < n.2.1) :
    (n.shift P.g t).event ∈ P.low := by
  have h := s.increasing S.sound.lower S.lower ht s.time lt
  simp only [n.self] at h
  exact ⟨s.in_patch ht, h.trans_le hl⟩

lemma crossing (st : Stage P p D true)
    (hl : P.l n.event ≤ 0) (hu : 0 ≤ P.u n.event) :
    (∀ᶠ u in 𝓝[<] n.2.1, (n.line (glass p) u).1 ∈ interior D.wedge ∩ D.punct) ∧
    (∀ᶠ u in 𝓝[>] n.2.1, (n.line (glass p) u).1 ∉ D.wedge) := by
  rw [st.actual]
  constructor
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (L.session.mem_nhds s.time),
      self_mem_nhdsWithin] with t ht lt
    exact st.arena (S.sound.sub (s.past hl ht lt))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (L.session.mem_nhds s.time),
      self_mem_nhdsWithin] with t ht gt
    have h := s.increasing S.sound.upper S.upper s.time ht gt
    simp only [n.self] at h
    exact (st.damp rfl).exit (s.in_patch ht) (hu.trans_lt h)

variable (st : Stage P p D cross) (hu : MapsTo (touch P.g) S.K U)
include st hu

lemma along (hl : n.event ∈ P.low) (line : ℝ → Finger)
    (eq : EqOn (n.line P.g) line L.I) :
    Leg p D U L.I n.2.1 line cross := by
  rw [← n.time]
  refine L.leg st hu s.plane s.event hl line ?_
    (fun t ht => (n.touch s.scale P.g t).trans (eq ht))
  rw [n.time, ← eq s.time, Node.start]

lemma nearby (hl : n.event ∈ P.low) :
    ∀ᶠ v : Node in 𝓝 n, Leg p D U L.I v.2.1 (v.line (glass p)) cross := by
  rw [st.actual]
  filter_upwards [s.near, Node.event_cont.continuousAt.eventually
    (S.sound.open_low.eventually_mem hl)] with v sv lv
  exact sv.along st hu lv _ fun _ _ => rfl

end Seat
end Window

namespace Anchor

variable {n : Node}
variable (h : Anchor P n.point) (st : Stage P p D cross)
variable (hs : n.1 ≠ 0) (hu : U ∈ 𝓝 (finger (glass p) n.1 n.2.1 n.2.2))

include h st hs hu

lemma seat :
    ∃ (S : Scope P) (L : Window S), L.Seat n ∧ MapsTo (touch P.g) S.K U := by
  rw [st.actual] at hu
  obtain ⟨S, mem, sub⟩ := h.scope hs hu
  obtain ⟨L, ha, hx⟩ := exists_window (a := n.plane P.g) (x := n.event)
    (S := S) (by rw [n.seed hs]; exact mem)
  exact ⟨S, L, ⟨ha, hx, hs⟩, sub⟩

lemma regular (lo : n.event ∈ P.low) :
    ∃ I, Session I n.2.1 ∧
      ∀ᶠ v : Node in 𝓝 n, Leg p D U I v.2.1 (v.line (glass p)) cross := by
  obtain ⟨_, _, s, m⟩ := h.seat st hs hu
  exact ⟨_, s.session, s.nearby st m lo⟩

lemma shift (le : P.l n.event ≤ 0) :
    ∀ᶠ t in 𝓝[<] n.2.1, ∃ I, Session I n.2.1 ∧ t ∈ I ∧
      Leg p D U I t (n.line (glass p)) cross ∧
      ∀ᶠ v : Node in 𝓝 (n.shift (glass p) t), Leg p D U I v.2.1 (v.line (glass p)) cross := by
  obtain ⟨S, L, s, m⟩ := h.seat st hs hu
  have c := s.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio n.2.1))
  filter_upwards [c.eventually s.near, self_mem_nhdsWithin] with t z ht
  have low := s.past le z.time ht
  refine ⟨_, s.session, z.time, z.along st m low _ ?_, ?_⟩
  · intro b hb
    simp only [st.actual, Node.line, path, Node.shift, (s.flows t z.time).flow_change (s.flows b hb)]
  · rw [show n.shift (glass p) t = _ by rw [st.actual]]
    exact z.nearby st m low

end Anchor

/-! ## Drum anchors -/

variable {s : Station c} {n : Node}

section
variable [c.Ready] (h : s.Deck D)
include h

private lemma orders : 1 ≤ depth c ∧ depth c + 2 ≤ Source.m s.v := by
  have r : (20 : ℝ) ≤ c.r := by budget c []
  have wt (i) : s.v.α i ≤ 0.01 := by
    rw [← h.nest.rates]; exact (h.sound.weights i).2.le
  have t : -(1/10) < s.v.s - (c.r + 1/2 : ℝ) := (abs_lt.mp h.host.feed.near).1
  unfold Source.m depth
  constructor <;> linarith only [r, wt 0, wt 1, t]

/-- Regular case. Patch away from axis; fictitious barriers, no tail. -/
private lemma regular_patch (hin : n.event ∈ interior D.wedge ∩ D.punct) (hz : n.2.2.2 ≠ 0) :
    ∃ P, Anchor P n.point ∧ Stage P (s.deckPlay D) D false ∧ n.event ∈ P.low := by
  have ht : 0 < ‖D.rel n.event‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hin.2)
  obtain ⟨d, pos, lt⟩ := exists_between ht
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  let f := fun x => L x - (L n.event + 1)
  have r : ContDiff ℝ 1 f := L.contDiff.sub contDiff_const
  let M := interior D.wedge ∩ D.punct ∩ {x | d < ‖D.rel x‖} ∩ {x | f x < 0}
  let G := glass (s.deckPlay D)
  let P : Patch := ⟨G, G, M, fun x => f x - 1, f, fun _ => 0, Source.m s.v⟩
  have op : IsOpen M := ((isOpen_interior.inter D.isOpen_punct).inter
    (isOpen_lt continuous_const D.rel_reg.continuous.norm)).inter
    (isOpen_lt r.continuous continuous_const)
  have mem : n.event ∈ M := ⟨⟨hin, lt⟩, by simp [f]⟩
  have met (x) (hx : x ∈ M) : TemporalAt ⊤ G x :=
    interior_subset (h.temporalAt ⟨interior_subset hx.1.1.1, hx.1.1.2⟩)
  have dry : P.Dry := ⟨rfl, fun _ hx => ⟨hx, hx.2⟩, fun _ _ => sub_sub_cancel ..⟩
  obtain ⟨dep, ord⟩ := orders h
  have sound : P.Sound := by
    refine ⟨op, fun x hx => (met x hx).of_le le_top, fun x hx => (met x hx.1).smooth, met,
      fun _ _ => rfl, fun _ _ => r.contDiffAt.sub contDiffAt_const, fun _ _ => r.contDiffAt,
      ?_, fun _ => ⟨le_rfl, zero_le_one⟩, rfl,
      dep.trans ((by linarith only : depth c ≤ _).trans ord), ?_⟩
    · intro x hx; rw [dry.rad _ hx]; exact ⟨zero_le_one, le_rfl⟩
    · intro x hx
      obtain ⟨_, hx⟩ := Eventually.exists hx
      exact (hx.2 (dry.low hx.1.1)).elim
  have pace0 : L (pace P.g n.point) = 1 := by
    change pace P.g n.point 0 = _
    simp [pace, Ray.event]
  have df : HasFDerivAt P.l L n.event := L.hasFDerivAt.sub_const _
  have slope (k) (dk : HasFDerivAt k L n.point.1.2) : 0 < slope P.g k n.point := by
    rw [slope, dk.fderiv, pace0]; exact zero_lt_one
  exact ⟨P, ⟨sound, n.time, mem, hz, slope _ (df.sub_const 1), slope _ df⟩,
    ⟨rfl, dep, ord, fun _ hx => hx.1.1.1, fun _ hx _ => sound.sub (dry.low hx), fun _ => dry,
      fun _ => ⟨d, pos, fun _ hx => le_of_lt hx.1.2⟩, by simp⟩, dry.low mem⟩

end

namespace Axis

/-- If axial drift vanishes then a future null velocity is vertical-positive
unless the covector has zero time component. -/
private lemma vertical {m : Mat 4} (h : Temporal m) (ha : axialV m = 0) (q : X 3)
    (ht : Ray.cov m 0 q 0 ≠ 0) : 0 < Ray.vel m 0 q 1 := by
  let e := X.cons 1 (0 : X 3)
  let k := (m.inv 0 0)⁻¹ / axialE m
  have neg : k < 0 := div_neg_of_neg_of_pos (inv_neg''.mpr h.inv_zero_neg) (axialE_pos h)
  have b (v : X 4) : m.bil v e = k * v 1 := by
    have a := mv_axialV h
    rw [ha] at a
    rw [Mat.bil_eq_dot, a, dotProduct_smul, X.dot_tail v]
    simp [slip, axis_pi, k, show v.tail 0 = v 1 from rfl]
  have f : Future m dtCov e := by
    refine ⟨?_, by simp [e, dtCov]⟩
    rw [b, show e 1 = 0 from rfl, mul_zero]
  have ne : m.bil (Ray.vel m 0 q) e ≠ 0 := by
    rw [h.lorentz.symm.bil, Mat.bil_eq_dot, Ray.mv_vel h, X.dot_tail]
    simpa [e] using ht
  have l := (h.bil_nonpos (Ray.future_vel h le_rfl q) f).lt_of_ne ne
  rw [b] at l
  exact lt_of_not_ge fun he => l.not_ge (mul_nonneg_of_nonpos_of_nonpos neg.le he)

private abbrev G (s : Station c) (D : Drum) := glass (s.deckPlay D)

section
variable [c.Ready] (h : s.Deck D)
include h

private lemma temporal (t : ℝ) : TemporalAt 2 (G s D) (D.axis t) :=
  (h.good.solves.pull_temporal (h.sound.axis_mem_wedge t).1.1).of_le (by budget c [])

private lemma zero (t : ℝ) : axialV (G s D (D.axis t)) = 0 := by
  have m := temporal h t
  have e : G s D = s.orbit.aligned := s.orbit.tensor_pull
  rw [Drum.axis, h.sound.center, e] at m ⊢
  apply axialV_zero _ m.temporal (h.good.winds.skew_zero t)
  exact (m.of_le (show 1 ≤ _ by norm_num)).smooth.comp _ (by fun_prop)

private lemma pace_pos (he : n.event = D.axis n.2.1) (hz : n.2.2.2 ≠ 0)
    (ht : (finger (G s D) n.1 n.2.1 n.2.2).2 0 ≠ 0) :
    0 < pace (G s D) n.point 1 := by
  have m := he.symm ▸ temporal h n.2.1
  have z := he.symm ▸ zero h n.2.1
  have g : Ray.Good (G s D) 0 n.2.1 n.2.2 := Ray.good_null.mpr ⟨m, hz⟩
  rw [pace, Node.point, W.tm_of, W.z_of, g.base, g.tick_eq, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr g.velocity_pos) (vertical m.temporal z _ fun e => ht
    (show n.1 * _ = _ from mul_eq_zero_of_right _ e))

end

variable {t : ℝ}

private abbrev cove (D : Drum) := interior (D.cove D.tail)
private abbrev width (D : Drum) := D.upper - D.lower
private def top (D : Drum) (x : X 4) := D.hi (D.θ x)
private def base (D : Drum) (x : X 4) := D.lo (D.θ x)
private def diff (D : Drum) (f : X 4 → ℝ) (x : X 4) := (D.v x - f x) / width D

private lemma top_eq : top D x = base D x + width D * D.ρ x := by
  unfold top base width Drum.hi Drum.lo barrier Drum.ρ; ring

section
variable (h : D.Sound)
include h

private lemma top_reg : ContDiff ℝ 1 (top D) := h.hi_reg.comp D.θ_reg

private lemma base_reg : ContDiff ℝ 1 (base D) := h.lo_reg.comp D.θ_reg

private lemma big (hx : x ∈ cove D) : x ∈ D.cove (20*D.tail) :=
  h.cove_mono (by linarith only [h.tail_pos]) (interior_subset hx)

private lemma interior_wedge (hx : x ∈ cove D) :
    x ∈ interior D.wedge ↔ D.v x < top D x :=
  ⟨fun i => Drum.interior_below i (h.cove_rel (big h hx)),
   fun lt => h.mem_interior_wedge (h.cove_full (big h hx)) (fun _ => lt)⟩

private lemma base_der : HasFDerivAt (base D) (0 : X 4 →L[ℝ] ℝ) (D.axis t) := by
  have m : IsLocalMax (base D) (D.axis t) := by
    refine Eventually.of_forall fun x => ?_
    rw [show base D (D.axis t) = 0 by simp [base]]
    exact mul_nonpos_of_nonneg_of_nonpos (h.ρ_nonneg x) (sub_nonpos.mpr
      (h.lower.le.trans ((by norm_num : (-1 : ℝ) ≤ 0).trans (Real.rpow_nonneg (h.ρ_nonneg x) _))))
  rw [← m.fderiv_eq_zero]
  exact ((base_reg h).contDiffAt.differentiableAt (by simp)).hasFDerivAt

private lemma top_der : HasFDerivAt (top D) (0 : X 4 →L[ℝ] ℝ) (D.axis t) := by
  have m : IsLocalMin D.ρ (D.axis t) := Eventually.of_forall fun x => by
    simpa using h.ρ_nonneg x
  have r := (h.ρ_reg.contDiffAt (x := D.axis t)).differentiableAt (by simp)
  have d := (base_der h).add (r.hasFDerivAt.const_mul (width D))
  rw [m.fderiv_eq_zero] at d
  rw [show top D = _ from funext fun _ => top_eq]
  simpa using! d

variable {f : X 4 → ℝ}

omit h in
private lemma diff_reg (r : ContDiff ℝ 1 f) : CAt 1 (diff D f) x :=
  ((D.v_reg.sub r).div_const _).contDiffAt

private lemma diff_neg : diff D f x < 0 ↔ D.v x < f x := by
  rw [diff, div_lt_iff₀ h.width_pos, zero_mul, sub_neg]

private lemma diff_pos (r : HasFDerivAt f (0 : X 4 →L[ℝ] ℝ) x)
    {v : X 4} (pos : 0 < v 1) : 0 < fderiv ℝ (diff D f) x v := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  have y : HasFDerivAt D.v L x := L.hasFDerivAt.sub_const (D.o 0)
  rw [show diff D f = (width D)⁻¹ • (D.v - f) from funext fun z => div_eq_inv_mul ..]
  rw [((y.sub r).const_smul ((width D)⁻¹)).fderiv, sub_zero]
  exact mul_pos (inv_pos.mpr h.width_pos) pos

private lemma diff_diff : diff D (base D) x - diff D (top D) x = D.ρ x := by
  rw [diff, diff, top_eq, ← sub_div, div_eq_iff h.width_pos.ne']; ring

end

private structure Clean (s : Station c) (D : Drum) (H : Metric) : Prop where
  reg (x : X 4) : x ∈ cove D → CAt ⊤ H x
  symm (x : X 4) : (H x).Symm
  low (x : X 4) : x ∈ cove D → D.v x < base D x → G s D x = H x
  band (x : ℋ (X 4)) : Ev (x ∈ D.strip ∧ x ∈ D.punct) →
    ordinary.Sym ⊤ (G s D - H) x (D.cost x) (D.ρ x ^ Source.m s.v)

section
variable [c.Ready] (h : s.Deck D)
include h

private lemma clean : ∃ H, Clean s D H := by
  obtain ⟨a, reg, pure⟩ := h.pull.split
  refine ⟨tensor a, ?_, fun x => unpack_swap (a x), ?_, ?_⟩
  · intro x hx
    have uc := ((reg x (Ev.all ⟨trivial, interior_subset hx⟩)).clm unpackCLM).uc
    exact contDiffAt_infty.mpr fun n => Ev.const_iff.mp (uc n le_top)
  · intro x hx hx'
    have p := PBH.bay_punct (D := D) hx'
    have e := (Ev.const_iff.mp pure.below) x trivial (interior_subset hx) p hx'.le
    exact congrArg unpackCLM (sub_eq_zero.mp e)
  · intro x hx
    have e := (pure.band x (hx.mono fun hx => ⟨trivial, hx⟩)).clm unpackCLM
    simp only [Pi.one_apply, one_mul] at e
    exact e

private lemma regular_near {H : Metric} (b : Clean s D H) :
    ∀ᶠ x in 𝓝 (D.axis t), TemporalAt ⊤ H x := by
  -- Approach the axis from strictly below.
  have a := h.sound.axis_interior_cove t h.sound.tail_pos
  have n := isOpen_interior.eventually_mem a
  have eq : G s D (D.axis t) = H (D.axis t) := by
    have : (PBH.inlet D t).NeBot := PBH.inlet_neBot
    refine tendsto_nhds_unique_of_eventuallyEq
      ((temporal h t).smooth.continuousAt.tendsto.mono_left PBH.inlet_nhds)
      ((b.reg _ a).continuousAt.tendsto.mono_left PBH.inlet_nhds) ?_
    filter_upwards [PBH.inlet_nhds n, self_mem_nhdsWithin] with x hx hx'
    exact b.low _ hx hx'
  have m : TemporalAt ⊤ H (D.axis t) := TemporalAt.of_symm (b.reg _ a)
    (eq ▸ (temporal h t).temporal) (Eventually.of_forall b.symm)
  filter_upwards [n, m.eventually_temporal.eventually_nhds] with x hx e
  exact ⟨b.reg _ hx, e⟩

end

private lemma weights (h : D.Sound) (i : Fin 4) :
    X.cons 0 (wt D.b) i ∈ Icc (0:ℝ) 1 := by
  refine Fin.cases (by simp) (fun j => ?_) i
  rw [X.cons_succ, wt]
  refine Fin.cases (by simp) (fun k => ?_) j
  rw [X.cons_succ]
  exact ⟨(h.weights k).1.le, (h.weights k).2.le.trans (by norm_num)⟩

private lemma costs : (fun i => D.ρ x ^ (-X.cons 0 (wt D.b) i)) = D.cost x := by
  ext i
  induction i using Fin.cases <;> simp [Drum.cost]

/-- Patch about the crossing. The normalized defining functions
`diff` for the barriers have difference exactly the tail radius. -/
private lemma crossing_patch [c.Ready] (h : s.Deck D) (hin : n.2.2.1 = D.o)
    (hz : n.2.2.2 ≠ 0) (ht : (finger (G s D) n.1 n.2.1 n.2.2).2 0 ≠ 0) :
    ∃ P, Anchor P n.point ∧ Stage P (s.deckPlay D) D true ∧
      P.l n.event ≤ 0 ∧ 0 ≤ P.u n.event := by
  obtain ⟨H, b⟩ := clean h
  have eq : n.event = D.axis n.2.1 := congrArg (X.cons _) hin
  have a := h.sound
  let M := interior {x | x ∈ cove D ∧ TemporalAt 2 (G s D) x ∧ TemporalAt ⊤ H x}
  have mem : n.event ∈ M := eq.symm ▸ mem_interior_iff_mem_nhds.mpr
    ((isOpen_interior.eventually_mem (a.axis_interior_cove _ a.tail_pos)).and
      (((temporal h _).eventually (by simp)).and (regular_near h b)))
  let P : Patch := ⟨G s D, H, M, diff D (top D), diff D (base D), X.cons 0 (wt D.b), Source.m s.v⟩
  have sub : P.D ⊆ cove D := fun _ hx => (interior_subset hx).1
  have sub' := sub.trans interior_subset
  have wet {x} (hx : x ∈ P.wet) : D.v x < top D x := (diff_neg a).mp hx.2
  have low {x} (hx : x ∈ P.low) : D.v x < base D x := (diff_neg a).mp hx.2
  have arena : P.wet ⊆ interior D.wedge ∩ D.punct := by
    intro x hx
    have i := (interior_wedge a (sub hx.1)).mpr (wet hx)
    exact ⟨i, a.interior_punct_wedge i⟩
  have strip : P.tail ⊆ D.strip := by
    rintro x ⟨hx, hn⟩
    exact ⟨(sub' hx.1).1, le_of_not_gt (fun hl => hn ⟨hx.1, (diff_neg a).mpr hl⟩), (wet hx).le⟩
  have rad (x) : P.rad x = D.ρ x := diff_diff a
  obtain ⟨dep, ord⟩ := orders h
  have exit {x} (hx : x ∈ P.D) (pos : 0 < P.u x) : x ∉ D.wedge :=
    fun hw => pos.not_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((a.wedge_on_cove (big a (sub hx))).mp hw)) a.width_pos.le)
  have stage : Stage P (s.deckPlay D) D true :=
    ⟨rfl, dep, ord, arena, fun _ hx e =>
      ⟨hx, (diff_neg a).mpr ((interior_wedge a (sub hx)).mp (e rfl))⟩,
      by simp, by simp, fun _ => ⟨sub', fun _ hx => (low hx).le,
        fun _ hx => ⟨strip hx, rad _⟩, rfl, exit⟩⟩
  have sound : P.Sound := by
    refine ⟨isOpen_interior, fun _ hx => (interior_subset hx).2.1, ?_,
      fun _ hx => (interior_subset hx).2.2, fun _ hx => b.low _ (sub hx.1) (low hx),
      fun _ _ => diff_reg (top_reg a), fun _ _ => diff_reg (base_reg a), ?_,
      weights a, X.cons_zero 0 (wt D.b), le_trans (by linarith only [dep]) ord, ?_⟩
    · intro x hx
      have t := interior_subset (h.temporalAt ⟨interior_subset (arena hx).1, (arena hx).2⟩)
      exact t.smooth
    · intro x hx
      rw [rad]
      exact ⟨a.ρ_nonneg x, (sub' hx).1.trans (a.tail_small.le.trans (by norm_num))⟩
    · have cost (x) : P.cost (D.ρ x) = D.cost x := costs
      intro x hx
      simp only [rad, cost]
      exact b.band x (hx.mono fun hx => ⟨strip hx, (arena hx.1).2⟩)
  have pos := pace_pos h eq hz ht
  refine ⟨P, ⟨sound, n.time, mem, hz,
    diff_pos (x := n.event) a (eq.symm ▸ top_der a) pos,
    diff_pos (x := n.event) a (eq.symm ▸ base_der a) pos⟩, stage, ?_⟩
  change diff D (base D) n.event ≤ 0 ∧ 0 ≤ diff D (top D) n.event
  simp [eq, diff, base, top]

end Axis

variable [c.Ready] (h : s.Deck D)
include h

theorem all_shift (hin : n.2.2.1 = D.o) (hs : n.1 ≠ 0) (hz : n.2.2.2 ≠ 0)
    (ht : (finger (glass (s.deckPlay D)) n.1 n.2.1 n.2.2).2 0 ≠ 0)
    (hu : U ∈ 𝓝 (finger (glass (s.deckPlay D)) n.1 n.2.1 n.2.2)) :
    ∀ᶠ t in 𝓝[<] n.2.1, ∃ I, Session I n.2.1 ∧ t ∈ I ∧
      Leg (s.deckPlay D) D U I t (n.line (glass (s.deckPlay D))) true ∧
      ∀ᶠ v : Node in 𝓝 (n.shift (glass (s.deckPlay D)) t),
        Leg (s.deckPlay D) D U I v.2.1 (v.line (glass (s.deckPlay D))) true := by
  obtain ⟨_, a, st, l⟩ := Axis.crossing_patch h hin hz ht
  exact a.shift st hs hu l.1

end Pinned.Track
end

-- end internal

public section

namespace Station
open Wedge Tail
variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}

open Pinned.Track Filter Topology

/-- Both regular short-time passages and passages through the axis. -/
theorem Deck.tracks (h : s.Deck D) : Pinned.Track.Has (s.deckPlay D) D := /-impl-/
  { regular σ t z hin hs hz _ hu := by
      obtain ⟨_, a, st, l⟩ := regular_patch h (n := (σ, t, z)) hin hz
      exact a.regular st hs hu l
    crossing σ t z hin hs hz ht _ hu := by
      filter_upwards [all_shift h (n := (σ, t, z)) hin hs hz ht hu]
      rintro _ ⟨I, hi, m, e, _⟩
      exact ⟨I, hi, m, e⟩ }

/-- Nearby launches in the crossing case are also admissible, with the
same time interval. -/
theorem Deck.crossings (h : s.Deck D) (σ t : ℝ) (z : Ray.Phase 3)
    (hin : z.1 = D.o) (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (ht : (finger (glass (s.deckPlay D)) σ t z).2 0 ≠ 0)
    (U : Set Finger) (hU : U ∈ 𝓝 (finger (glass (s.deckPlay D)) σ t z)) :
    ∀ᶠ a in 𝓝[<] t, ∃ I, Session I t ∧ a ∈ I ∧
      ∀ᶠ x : ℝ × ℝ × Ray.Phase 3 in
          𝓝 (σ, a, Ray.flow (glass (s.deckPlay D)) 0 t a z),
        Leg (s.deckPlay D) D U I x.2.1
          (path (glass (s.deckPlay D)) x.1 x.2.1 x.2.2) true := /-impl-/ by
  filter_upwards [all_shift h (n := (σ, t, z)) hin hs hz ht hU]
  rintro _ ⟨I, hi, m, _, e⟩
  exact ⟨I, hi, m, e⟩

/-- A transverse ray at the axis crosses strictly through
the upper barrier. -/
theorem Deck.crossing (h : s.Deck D) (σ t : ℝ) (z : Ray.Phase 3)
    (hin : z.1 = D.o) (hz : z.2 ≠ 0)
    (ht : (finger (glass (s.deckPlay D)) σ t z).2 0 ≠ 0) :
    let line := path (glass (s.deckPlay D)) σ t z
    (∀ᶠ u in 𝓝[<] t, (line u).1 ∈ interior D.wedge ∩ D.punct) ∧
      ∀ᶠ u in 𝓝[>] t, (line u).1 ∉ D.wedge := /-impl-/ by
  have hs : σ ≠ 0 := left_ne_zero_of_mul ht
  obtain ⟨_, a, st, l, r⟩ := Axis.crossing_patch h (n := (σ, t, z)) hin hz ht
  obtain ⟨_, _, seat, _⟩ := a.seat st hs univ_mem
  exact seat.crossing st l r

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
