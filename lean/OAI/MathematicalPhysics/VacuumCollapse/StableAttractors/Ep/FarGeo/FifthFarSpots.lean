module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Placement
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSceneSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSceneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitActual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Visit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled

/-! # Carrier geometry: width footprints and venue of local charge interactions

See Far.1 and Beam.2. Downstream of geometry and layout, upstream of Beam analysis.

* `Stage c x`: the cell c can present all active shifts at x for gap and
  merger analysis. For interaction cell, one is near its center at
  cut scale (not necessarily interaction *width* yet); for leg cell,
  in a strip with vertices excluded at seam precision. More flexible
  than actually being in a cell view.
* `Copy`: charge occurrence (proximity to one designated core
  at a specified precision). Harmonic or mixed identified with
  track or vertex footprint. At width level this is the radius
  criterion. `Live` if occurrence at seam precision presents
  the phase; follows from allowance or mask activity.
* Role on stage is a word over the cell slots. For strict allowance,
  word is enabled (its slots occupy at width), an additive condition
  permitting merger. For coverage via the actual cell geometry
  (including the time partitions), see `Venues`.

Widths: `K.Bd (-a)` for the beam width (inverse H up to
subpower). Then buffer `-0.9998 * a` (mask definition),
seam `-0.9994 * a`, cut `-0.998 * a`. Numerous estimates
here (see tactics `vdom`, `dominance`) turn on these strict
exponent gaps.

Definitional matches: `Cell.birthEp` and `Placement.birth`;
placement tube and cell tube in corresponding slot; carrier
via placement (we use even the unexposed bodies here).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo

set_option autoImplicit false

open scoped Dominance Est EvRW Price VDom VPrice

open Kit Far Filter Topology
open scoped Accelerate EstAuto

open Cell (cut_mag)
open Placement

/-- Width exponent ordering: here we only need a > 0. -/
scoped macro "widths" : term => `(by price only [a_pos])

/-- Inputs for the geometry of footprints and carriers. -/
class Incidence [Epoch] : Prop extends Designed, Routing, GoodDucts

/-! ## Basic lemmas -/

variable {b b' : ℝ} {p q : ℋ Port} {i j : ℋ ℤ} {x y : ℋ (X 4)}
    {v v' : ℋ Vertex} {c : ℋ Cell}
    {t : ℋ ℝ} {d : ℋ Duct}

lemma evsplit (p : ℋ Prop) : Ev p ∨ Ev (¬ p) := by rw [Ev.not_iff]; exact em _

lemma leg_choice (c : ℋ Cell) : Ev (c.leg = none) ∨ ∃ p : ℋ Port, Ev (c.leg = some p) := by
  rw [← Ev.exists_iff (r := fun p => c.leg = some p), ← Ev.or_iff]
  evt []
  cases c.leg <;> simp

lemma leg_ne (h : Ev (c.leg = some p)) : Ev (c.leg ≠ none) := by evt [h]; simp [h]

lemma split_back :
    K.Bd b (d.back x - X.cons t 0) ↔ K.Bd b (d.time x - t) ∧ K.Bd b (d.labels x) := by
  have e : Ev (d.back x - X.cons t 0 = X.cons (d.time x - t) (d.labels x)) := by
    evt []
    conv => lhs; lhs; rw [← X.cons_tail (d.back x)]
    rw [← X.cons_sub, sub_zero]
    rfl
  evrw [e]
  constructor
  · intro h
    exact ⟨by simpa using h.coord 0, by simpa using h.tail⟩
  · rintro ⟨l, r⟩
    est

def Around (b : ℝ) (x : ℋ (X 4)) (S : ℋ (Set (X 4))) : Prop :=
  ∃ y : ℋ (X 4), Ev (y ∈ S) ∧ K.Bd b (x - y)

variable {S : ℋ (Set (X 4))}

lemma Around.move (h : Around b x S) (d : K.Bd b (y - x)) : Around b y S :=
  let ⟨z, g, a⟩ := h
  ⟨z, g, by vdom [a, d]⟩

lemma Around.distance (h : Around b x S) : K.Bd b (Metric.infDist x S) := by
  obtain ⟨y, g, d⟩ := h
  have e : Ev (0 ≤ Metric.infDist x S ∧ Metric.infDist x S ≤ dist x y) :=
    g.mono fun h => ⟨Metric.infDist_nonneg, Metric.infDist_le_dist_of_mem h⟩
  vdom [d, e]

lemma around (g : Ev S.Nonempty) (d : K.Bd b (Metric.infDist x S)) : Around b x S := by
  have h : Ev (∃ y ∈ S, dist x y < Metric.infDist x S + K.val ^ b) :=
    g.mono fun h => (Metric.infDist_lt_iff h).mp
      (lt_add_of_pos_right _ (Real.rpow_pos_of_pos K.pos _))
  simp only [Ev.exists_iff, Ev.and_iff] at h
  obtain ⟨y, m, e⟩ := h
  exact ⟨y, m, by vdom [e, d]⟩

variable [Epoch]

lemma cut_pos : Ev (0 < cutWidth) := .all Cell.cut_pos

lemma has_out (h : Ev (c.Has p)) : Ev (board.HasOut p) := by evt [h]; exact h.out

lemma visit_slot (h : Ev (c.Has p)) : Ev (Visits p (c.birthEp p) c.vertex c.ep) := by
  evt [h]; exact ⟨h.vertex, rfl⟩

lemma visit_unique (h : Ev (Visits p i v j)) {p' : ℋ Port} {i' : ℋ ℤ}
    (h' : Ev (Visits p' i' v j)) (e : Ev (p = p')) : Ev (i = i') := by
  evt [h, h', e]
  rw [← h.2, ← h'.2, e]

lemma has_leg (ok : Ev c.Ok) (hl : Ev (c.leg = some p)) : Ev (c.Has p) := by
  evt [ok, hl]; exact ok.leg hl

/-! ## Width footprints -/

/-- A vertex neighborhood at exponent b. -/
structure Spot (b : ℝ) (v : ℋ Vertex) (j : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  valid : Ev (board.HasVertex v)
  dist : K.Bd b (x - event v j)

/-- Track footprint, ignoring time cutoffs. -/
structure Strip (b : ℝ) (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  valid : Ev (board.HasOut p)
  inside : Duct.Inside (duct p i) x
  labels : K.Bd b ((duct p i).labels x)

/-- Track footprint. -/
structure Foot (b : ℝ) (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4)) : Prop extends Strip b p i x where
  birth : K.Bd b (max 0 ((duct p i).birth - (duct p i).time x))
  stop : K.Bd b (max 0 ((duct p i).time x - ((duct p i).stop + cutWidth)))

/-- A cell as local venue for interactions. Either the interaction near
a vertex, or a leg with no vertices near the point at seam precision. -/
structure Stage (c : ℋ Cell) (x : ℋ (X 4)) : Prop where
  ok : Ev c.Ok
  int : Ev (c.leg = none) → Spot (-0.998 * a) c.vertex c.ep x
  leg {p : ℋ Port} : Ev (c.leg = some p) → Strip (-0.9994 * a) p (c.birthEp p) x
  lone : Ev (c.leg ≠ none) → ∀ (v : ℋ Vertex) (i : ℋ ℤ), ¬ Spot (-0.9994 * a) v i x

derive_ev Spot, Strip, Foot, Stage

lemma Spot.mono (h : Spot b v i x) (le : b ≤ b') : Spot b' v i x :=
  ⟨h.valid, h.dist.mono le⟩

lemma Strip.mono (h : Strip b p i x) (le : b ≤ b') : Strip b' p i x :=
  ⟨h.valid, h.inside, h.labels.mono le⟩

lemma Foot.mono (h : Foot b p i x) (le : b ≤ b') : Foot b' p i x :=
  ⟨h.toStrip.mono le, h.birth.mono le, h.stop.mono le⟩

lemma Spot.stage (s : Spot (-0.998 * a) v i x) : Stage (.int v i) x where
  ok := s.valid
  int _ := s
  leg h := by exfalso; apply Ev.const_iff.mp; evt [h]; cases h
  lone h := by exfalso; apply Ev.const_iff.mp; evt [h]; exact h rfl

lemma Strip.stage (s : Strip (-0.9994 * a) p i x) : ∃ c : ℋ Cell, Stage c x := by
  by_cases h : ∃ (v : ℋ Vertex) (j : ℋ ℤ), Spot (-0.9994 * a) v j x
  · obtain ⟨_, _, g⟩ := h
    exact ⟨_, (g.mono widths).stage⟩
  refine ⟨Cell.flight p i, ?_, ?_, ?_, fun _ _ _ g => h ⟨_, _, g⟩⟩
  · evt [s.valid]; exact Cell.flight_ok ‹_› _
  · intro h; exfalso; apply Ev.const_iff.mp; evt [h]; cases h
  · intro q e
    have g : Ev (q = p) := by evt [e]; exact Option.some.inj e.symm
    evrw [g]
    simpa only [Cell.birthEp_flight]

section
variable [Incidence]

lemma visit_birth (h : Ev (Visits p i v j)) : Ev ((duct p i).birth ≤ vertexTime v j) := by
  have g := Routing.visit h
  rcases evsplit (v = p.birth) with e | e
  · evt [e, g.birth] with e h
    exact (h e).ge
  · evt [(g.second e).1] with h
    exact h.le

lemma has_vertex (h : Ev c.Ok) : Ev (board.HasVertex c.vertex) := by
  evt [h, cellNet]
  exact h.vertex

lemma visit_vertex (h : Ev (Visits p i v j)) : Ev (board.HasVertex v) := by
  refine has_vertex (c := .int v j) ?_
  evt [h, cellNet]
  exact Cell.Has.ok (p := p) ⟨h.1, .inl rfl⟩

lemma rad (i : ℋ ℤ) (hp : Ev (board.HasOut p)) : K.Lo (-0.985 * a) (duct p i).radius := by
  dominance only [(GoodDucts.good i hp).radius_lo]

lemma Spot.unique (h : Spot b v i x) (h' : Spot b' v' j x) (hb : b < 0) (hb' : b' < 0) :
    Ev (v = v') ∧ Ev (i = j) :=
  Ev.and_iff.mp (Routing.distinct h.valid h'.valid (by vdom [h.dist, h'.dist, hb, hb']))

lemma Spot.through (h : Spot b v j x) (hb : b < 0) (s : Strip b' p i x) :
    Ev (Visits p i v j) :=
  Routing.through s.valid s.inside h.valid (by vdom [h.dist, hb])

lemma clear (i : ℋ ℤ) (h : Ev (board.HasOut p)) :
    Duct.Clear (duct p i) (ER.tensor g0) z z := (GoodDucts.good i h).clear

lemma birth_times (i : ℋ ℤ) (hp : Ev (board.HasOut p)) :
    Ev ((duct p i).birth ∈ times (duct p i)) := by
  evt [(clear i hp).stop, cut_pos] with s c
  exact ⟨le_rfl, s.le.trans (le_add_of_nonneg_right c.le)⟩

lemma ray_nonempty (i : ℋ ℤ) (hp : Ev (board.HasOut p)) :
    Ev (ray (duct p i)).Nonempty := (birth_times i hp).mono fun h => ⟨_, _, h, rfl⟩

lemma times_here (hp : Ev (board.HasOut p)) (ht : Ev (t ∈ times (duct p i))) :
    Duct.Here (duct p i) (X.cons t 0) := by
  constructor
  · change Ev ((duct p i).birth ≤ t ∧ t ≤ (duct p i).stop + cutWidth) at ht
    simp only [X.cons_zero, Duct.over]
    vdom [ht, cut_mag, rad i hp, a_pos]
  · simp only [X.tail_cons]
    dominance only

lemma foot_at (hp : Ev (board.HasOut p)) (r : K.Lo b (duct p i).radius)
    (l : Ev (t ∈ times (duct p i))) (d : K.Bd b (x - (duct p i).emb (X.cons t 0))) :
    Foot b p i x ∧ K.Bd b ((duct p i).time x - t) := by
  obtain ⟨i', k⟩ := (clear i hp).halo (x := x) (times_here hp l) (by vdom [r, d])
  have s : K.Bd b ((duct p i).back x - X.cons t 0) := by vdom [k, d]
  obtain ⟨a, f⟩ := split_back.mp s
  change Ev ((duct p i).birth ≤ t ∧ t ≤ (duct p i).stop + cutWidth) at l
  exact ⟨⟨⟨hp, i', f⟩, by vdom [l, a], by vdom [l, a]⟩, a⟩

lemma Around.foot (h : Around b x (ray (duct p i)))
    (hp : Ev (board.HasOut p)) (r : K.Lo b (duct p i).radius) : Foot b p i x := by
  obtain ⟨y, g, d⟩ := h
  change Ev (∃ t ∈ times (duct p i), (duct p i).emb (X.cons t 0) = y) at g
  obtain ⟨t, u⟩ := Ev.exists_iff.mp g
  obtain ⟨l, e⟩ := Ev.and_iff.mp u
  evrw [← e] at d
  exact (foot_at hp r l d).1

lemma Foot.trail (h : Foot b p i x) :
    ∃ t : ℋ ℝ, Ev (t ∈ times (duct p i)) ∧ K.Bd b (x - (duct p i).emb (X.cons t 0)) := by
  let t : ℋ ℝ := max (duct p i).birth (min ((duct p i).stop + cutWidth) ((duct p i).time x))
  have g := clear i h.valid
  have l : Ev (t ∈ times (duct p i)) := by
    change Ev ((duct p i).birth ≤ t ∧ t ≤ (duct p i).stop + cutWidth)
    evt [birth_times i h.valid] with k
    exact ⟨le_max_left .., max_le k.2 (min_le_left ..)⟩
  refine ⟨t, l, ?_⟩
  have d : K.Bd b ((duct p i).time x - t) := by unfold t; vdom [h.birth, h.stop]
  vdom [g.lip (times_here h.valid l) h.inside.here, split_back.mpr ⟨d, h.labels⟩, h.inside.eq]

lemma Foot.ray (h : Foot b p i x) : Around b x (ray (duct p i)) := by
  obtain ⟨t, m, e⟩ := h.trail
  exact ⟨_, m.mono (fun h => ⟨t, h, rfl⟩), e⟩

/-! ## Contact geometry: track overlaps sharpen to a vertex; stages -/

lemma Spot.walk (h : Spot b v j x) (hp : Ev (Visits p i v j))
    (hb : -a ≤ b) (bc : b ≤ -0.985 * a) :
    Foot b p i x ∧ K.Bd b ((duct p i).time x - vertexTime v j) := by
  have g := Routing.visit hp
  have ps : Ev (board.HasOut p) := hp.mono fun h => h.1.1
  apply foot_at ps ((rad i ps).mono bc)
  · evt [visit_birth hp, g.stop, cut_pos] with a b c
    exact ⟨a, b.le.trans (le_add_of_nonneg_right c.le)⟩
  · vdom [h.dist, g.center, hb]

lemma Strip.contact (h : Strip b p i x) (h' : Strip b q j x)
    (hb : -a ≤ b) (bc : b < 0) (hne : Ev ((p, i) ≠ (q, j))) :
    ∃ (v : ℋ Vertex) (k : ℋ ℤ), Spot b v k x ∧ Ev (Visits p i v k) ∧ Ev (Visits q j v k) := by
  obtain ⟨v, k, hv, dist⟩ := (Routing.contact h.valid h.inside h'.valid h'.inside hne hb bc
    h.labels h'.labels (by vdom [])).2
  obtain ⟨hl, hr⟩ := Ev.and_iff.mp hv
  exact ⟨v, k, ⟨visit_vertex hl, dist⟩, hl, hr⟩

lemma Strip.unique (h : Strip b p i x) (h' : Strip b p j x)
    (hb : -a ≤ b) (bc : b < 0) : Ev (i = j) := by
  by_contra hn
  obtain ⟨_, _, _, hp, hq⟩ := h.contact h' hb bc (by
    evt [Ev.not_iff.mpr hn] with t; simp [t])
  exact hn (visit_unique hp hq (by evt []; rfl))

lemma Strip.sharp (h : Strip b p i x) (h' : Strip b q j x)
    (hb : -a ≤ b) (bc : b < 0) (hne : Ev (p ≠ q))
    {k : ℋ ℤ} (s : Spot b' v k x) (hs : b' < 0) : Spot b v k x := by
  obtain ⟨_, _, g, -⟩ := h.contact h' hb bc (by evt [hne]; simp [hne])
  obtain ⟨e, d⟩ := s.unique g hs bc
  evrw [e, d]
  exact g

namespace Stage
variable (s : Stage c x)
include s

lemma vertex : Ev (board.HasVertex c.vertex) := has_vertex s.ok

lemma strip (hp : Ev (c.Has p)) : Strip (-0.998 * a) p (c.birthEp p) x := by
  rcases evsplit (c.leg = none) with e | e
  · exact ((s.int e).walk (visit_slot hp) widths widths).1.toStrip
  · apply Strip.mono (s.leg (by evt [hp, e]; exact hp.leg e))
    exact widths

lemma of_strip (h : Strip (-0.9994 * a) p i x) : Ev (c.Has p) ∧ Ev (i = c.birthEp p) := by
  rcases leg_choice c with e | ⟨q, e⟩
  · have t := (s.int e).through widths h
    exact ⟨by evt [e, t]; exact ⟨t.1, .inl e⟩, by evt [t]; exact t.2.symm⟩
  · rcases evsplit ((p, i) = (q, c.birthEp q)) with f | f
    · rw [← Ev.and_iff]
      evt [f, has_leg s.ok e] with f k
      obtain ⟨l, r⟩ := Prod.mk.inj f
      rw [l]
      exact ⟨k, r⟩
    · obtain ⟨_, _, g, -⟩ := h.contact (s.leg e) widths widths f
      exact (s.lone (leg_ne e) _ _ g).elim

lemma of_spot (h : Spot (-0.9994 * a) v i x) :
    Ev (c.leg = none) ∧ Ev (v = c.vertex) ∧ Ev (i = c.ep) := by
  rcases evsplit (c.leg = none) with e | e
  · exact ⟨e, h.unique (s.int e) widths widths⟩
  · exact (s.lone e _ _ h).elim

end Stage

end

/-! ## Occurrences of a charge

`Copy` uses spatial proximity to a core, hence footprint (track or
vertex) and uniqueness of copy. At width scale this corresponds
precisely to radius. -/

structure Copy (b : ℝ) (r : ℋ Charge) (i : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  valid : Ev (r.Valid board book)
  near : Around b x (core r i)

derive_ev Copy

variable {r : ℋ Charge} {n : ℋ ℤ} {w : ℋ Word}

lemma Copy.spot (h : Copy b (.mixed v w) i x) : Spot b v i x := by
  refine ⟨by evt [h.valid] with g; exact g.1, ?_⟩
  obtain ⟨y, g, d⟩ := h.near
  change Ev (y = event v i) at g
  evrw [← g]
  exact d

lemma in_zone {i : ℤ} [Cur] {r : Charge} {y : X 4} (h : y ∈ core r i) : y ∈ zone r :=
  Set.mem_iUnion.mpr ⟨i, h⟩

lemma Copy.allow (h : Copy (-a) r i x) (ht : tightWord r.length) : K.Allowed carrier r x := by
  refine allowed_iff.mpr ⟨h.valid, ht, ?_⟩
  obtain ⟨y, g, d⟩ := h.near
  have a : Around (-a) x (zone r) := ⟨y, g.mono (fun h => in_zone h), d⟩
  change K.Bd 0 (H.val * Metric.infDist x (zone r))
  vdom [a.distance]

lemma low (x : ℋ (X 4)) : K.Allowed carrier .lf x :=
  Copy.allow (i := 0) ⟨by evt []; trivial, x, by evt []; trivial, by vdom []⟩ (tightWord_const 0)

lemma tone (h : K.Allowed carrier (.harm p n) x) : Tone n :=
  ⟨by evt [(allowed_iff.mp h).1] with z; exact z.2, (allowed_iff.mp h).2.1⟩

section
variable [Incidence]

lemma Copy.foot (h : Copy b (.harm p n) i x) (hb : b ≤ -0.985 * a) :
    Foot b p i x := by
  have hp : Ev (board.HasOut p) := by evt [h.valid] with g; exact g.1
  exact h.near.foot hp ((rad i hp).mono hb)

lemma Copy.unique (h : Copy (-0.9994 * a) r i x) (h' : Copy (-0.9994 * a) r j x)
    (ne : Ev (r ≠ .lf)) : Ev (i = j) := by
  rcases split_charge r with e | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> evrw [e] at h <;> evrw [e] at h'
  · evt [ne, e]; exact (ne e).elim
  · exact Strip.unique (h.foot widths).toStrip (h'.foot widths).toStrip
      widths widths
  · exact (h.spot.unique h'.spot widths widths).2

lemma Copy.stage (h : Copy (-0.9994 * a) r i x) (ne : Ev (r ≠ .lf)) : ∃ c : ℋ Cell, Stage c x := by
  rcases split_charge r with e | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> evrw [e] at h
  · exact (Ev.not_iff.mp ne e).elim
  · exact (h.foot widths).toStrip.stage
  · exact ⟨_, (h.spot.mono widths).stage⟩

lemma core_nonempty (hr : Ev (r.Valid board book)) (i : ℋ ℤ) :
    Ev (core r i).Nonempty := by
  revert hr
  rcases split_charge r with e | ⟨p, _, e⟩ | ⟨_, _, e⟩ <;> evrw [e] <;> intro hr
  · evt []; exact ⟨0, trivial⟩
  · have hp : Ev (board.HasOut p) := by evt [hr]; exact hr.1
    exact ray_nonempty i hp
  · evt []; exact ⟨_, rfl⟩

lemma allowed_copy (h : K.Allowed carrier r x) : ∃ i : ℋ ℤ, Copy (-a) r i x := by
  obtain ⟨v, _, b⟩ := allowed_iff.mp h
  change K.Bd 0 (H.val * Metric.infDist x (zone r)) at b
  obtain ⟨y, g, d⟩ : Around (-a) x (zone r) := by
    refine around ?_ (by vdom [b])
    evt [core_nonempty v 0] with h
    exact h.imp (fun _ => in_zone)
  simp only [zone, Set.mem_iUnion, Ev.exists_iff] at g
  exact let ⟨i, g⟩ := g; ⟨i, v, y, g, d⟩

lemma Foot.allow (h : Foot (-a) p i x) (t : Tone n) : K.Allowed carrier (.harm p n) x :=
  Copy.allow (i := i) ⟨h.valid.and t.nonzero, h.ray⟩ t.tight

lemma Foot.harmonic (h : Foot (-a) p i x) (t : tightWord n.natAbs) :
    K.Allowed carrier (.harmonic p n) x := by
  rcases evsplit (n = 0) with e | e
  · evrw [e]; simp only [Charge.harmonic_zero]; exact low x
  have z : Ev (Charge.harmonic p n = .harm p n) := by evt [e]; exact ite_eq_right e
  evrw [z]
  exact h.allow ⟨e, t⟩

lemma Spot.allow (h : Spot (-a) v i x) (valid : Ev (r.Valid board book))
    (tight : tightWord r.length)
    (atv : Ev (r.AtVertex board v)) : K.Allowed carrier r x := by
  revert valid tight atv
  rcases split_charge r with e | ⟨p, n, e⟩ | ⟨v', w, e⟩ <;> evrw [e] <;> intro valid tight atv
  · exact low x
  · have g : Ev (Visits p (Placement.birth v i p) v i) := by evt [atv]; exact ⟨atv, rfl⟩
    exact Copy.allow ⟨valid, (h.walk g le_rfl widths).1.ray⟩ tight
  · refine Copy.allow (i := i) ⟨valid, event v i, ?_, h.dist⟩ tight
    change Ev (v' = v) at atv
    evt [atv]; rw [atv]; exact rfl

end

/-! ## Localization -/

lemma buffer_pos : Ev (0 < buffer) := .all (Real.rpow_pos_of_pos H.pos _)
lemma buffer_mag : K.Mag (-0.9998 * a) buffer := Cell.width_mag _

/-- Motion on the fog plateau: the raw phase at a copy represents. -/
structure LiveCopy (r : ℋ Charge) (i : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  mem : Ev (r ∈ carrier.charges)
  copy : Copy (-0.9994 * a) r i x
  phase : Ev (carrier.phase r =ᶠ[𝓝 x] raw r i)

def Live (r : ℋ Charge) (x : ℋ (X 4)) : Prop := ∃ i : ℋ ℤ, LiveCopy r i x

derive_ev LiveCopy

lemma Live.mem (l : Live r x) : Ev (r ∈ carrier.charges) := let ⟨_, h⟩ := l; h.mem

lemma Live.valid (l : Live r x) : Ev (r.Valid board book) := let ⟨_, h⟩ := l; h.copy.valid

lemma exclude (valid : Ev (r.Valid board book)) (s : ℋ (Set ℤ))
    (h : ∀ i : ℋ ℤ, Ev (i ∈ s) → ¬ Copy (-0.9994 * a) r i x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ i ∈ s, fog (core r i) (3 * buffer) y = 0) := by
  have g : Ev (∀ i ∈ s, ∀ z ∈ core r i, 7 * buffer ≤ dist x z) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro i hi z hz
    by_contra ne
    exact h i hi ⟨valid, z, hz, by vdom [ne, buffer_mag, a_pos]⟩
  evt [g, buffer_pos] with g b
  filter_upwards [Metric.ball_mem_nhds x b] with y hy i hi
  apply fog_eq_zero (by positivity)
  intro z hz
  vprice only [hy, g i hi z hz]

lemma absent (valid : Ev (r.Valid board book)) (h : ¬ ∃ i : ℋ ℤ, Copy (-0.9994 * a) r i x) :
    Ev (carrier.phase r =ᶠ[𝓝 x] 0) := by
  have g := exclude (x := x) valid Set.univ (fun i _ e => h ⟨i, e⟩)
  evt [g]
  filter_upwards [g] with y hy
  simp only [Set.mem_univ, true_implies] at hy
  change Placement.phase _ _ = 0
  simp [Placement.phase, hy]

section
variable [Incidence]

lemma mask (h : K.Allowed carrier r x) : Ev (carrier.mask r =ᶠ[𝓝 x] 1) := by
  obtain ⟨i, c⟩ := allowed_copy h
  obtain ⟨y, g, d⟩ := c.near
  have e : Ev (dist x y ≤ buffer) := by vdom [d, buffer_mag, buffer_pos, a_pos]
  evt [g, e, buffer_pos] with g e bp
  exact fog_eventually_one bp (in_zone g) e

lemma Copy.localize (h : Copy (-0.9994 * a) r i x) :
    Ev (carrier.phase r =ᶠ[𝓝 x] fog (core r i) (3 * buffer) * raw r i) := by
  rcases evsplit (r = .lf) with e | ne
  · evrw [e]
    evt []
    filter_upwards with y
    simp [carrier_phase_lf, raw]
  have g := exclude (x := x) h.valid {j | j ≠ i} (fun _ e f => Ev.not_iff.mp e (f.unique h ne))
  evt [g]
  filter_upwards [g] with y hy
  change Placement.phase _ _ = _
  exact tsum_eq_single i fun j he => by rw [hy j he, zero_mul]

lemma lit (mem : Ev (r ∈ carrier.charges)) (near : Ev (y ∈ core r i))
    (d : Ev (dist x y ≤ 3 * buffer)) : LiveCopy r i x := by
  have h : Copy (-0.9994 * a) r i x :=
    ⟨by evt [mem]; exact (mem_charges.mp mem).1, y, near, by vdom [d, buffer_mag, a_pos]⟩
  refine ⟨mem, h, ?_⟩
  evt [near, d, h.localize, buffer_pos] with n d g b
  refine g.trans ?_
  filter_upwards [fog_eventually_one (by positivity) n d] with z hz
  simp [hz]

lemma Copy.live (h : Copy (-a) r i x) (mem : Ev (r ∈ carrier.charges)) : LiveCopy r i x :=
  let ⟨_, g, d⟩ := h.near
  lit mem g (by vdom [d, buffer_mag, buffer_pos, a_pos])

lemma live (h : K.Allowed carrier r x) : Live r x :=
  let ⟨_, c⟩ := allowed_copy h
  ⟨_, c.live h.mem⟩

lemma masked (mem : Ev (r ∈ carrier.charges)) (h : ¬ Ev (carrier.mask r =ᶠ[𝓝 x] 0)) : Live r x := by
  have t : Ev (∃ i y, y ∈ core r i ∧ dist x y ≤ 3 * buffer) := by
    evt [Ev.not_iff.mpr h, buffer_pos] with n b
    by_contra! e
    apply n
    exact fog_eventually_zero (s := zone r) b fun y hy => by
      obtain ⟨i, g⟩ := Set.mem_iUnion.mp hy
      price only [b, e i y g]
  simp only [Ev.exists_iff, Ev.and_iff] at t
  exact let ⟨_, _, g, d⟩ := t; ⟨_, lit mem g d⟩

lemma Live.stage (l : Live r x) (ne : Ev (r ≠ .lf)) : ∃ c : ℋ Cell, Stage c x :=
  let ⟨_, h⟩ := l
  h.copy.stage ne

end

/-! ## Role of a charge on a stage

`Role` is what we get at copy level; at width level we also get
`Enabled`. Then merge by word addition. -/

def word : ℋ (Cell → Charge → Word) := fun c r => r.word board c.vertex
def script : ℋ (Cell → Word → X 4 → ℝ) := fun c => form c.vertex c.ep
def Supported : ℋ (Cell → Word → Prop) := fun c w => w.support ⊆ c.slots

structure Role (c : ℋ Cell) (r : ℋ Charge) (i : ℋ ℤ) : Prop where
  here : Ev (r.AtVertex board c.vertex)
  supp : Ev (Supported c (word c r))
  raw_eq : Ev (raw r i = script c (word c r))

derive_ev Role

structure Enabled (c : ℋ Cell) (x : ℋ (X 4)) (w : ℋ Word) : Prop where
  supp : Ev (Supported c w)
  tight : tightWord (mass w)
  foot {k : ℋ Addr} : Ev (k ∈ w.support) → Foot (-a) (c.port k) (c.birthEp (c.port k)) x

lemma Enabled.add {w' : ℋ Word} (h : Enabled c x w) (g : Enabled c x w') :
    Enabled c x (w + w') where
  supp := by evt [h.supp, g.supp] with a b; exact support_add a b
  tight := (h.tight.add g.tight).smaller (by evt []; exact mass_add ..)
  foot {k} e := by
    have t : Ev (k ∈ w.support ∨ k ∈ w'.support) := by
      evt [e]
      exact Finset.mem_union.mp (Finsupp.support_add e)
    exact (Ev.or_iff.mp t).elim h.foot g.foot

lemma slots {k : ℋ Addr} (h : Ev (Supported c w)) (hk : Ev (k ∈ w.support)) :
    Ev (k ∈ c.slots) := by
  evt [h, hk]; exact h hk

section
variable [Incidence]

lemma slot_has {k : ℋ Addr} (hc : Ev c.Ok) (hk : Ev (k ∈ c.slots)) : Ev (c.Has (c.port k)) := by
  evt [hc, hk, cellNet]; exact hc.has hk

lemma port_slot (hp : Ev (c.Has p)) : Ev (c.port (c.slot p) = p) := by
  evt [hp, cellNet]; exact hp.port

namespace Stage
variable (s : Stage c x)
include s

lemma role (h : Copy (-0.9994 * a) r i x) : Role c r i := by
  revert h
  rcases split_charge r with e | ⟨p, n, e⟩ | ⟨v, w, e⟩ <;> evrw [e] <;> intro h
  · refine ⟨by evt []; trivial, ?_, ?_⟩
    · evt []; simp [Supported, word, Charge.word]
    · evt []; funext; simp [raw, script, form, word, Charge.word, eval]
  · obtain ⟨hp, b⟩ := s.of_strip (h.foot widths).toStrip
    refine ⟨by evt [hp]; exact hp.vertex, ?_, ?_⟩
    · evt [hp, cellNet]
      change (single (c.slot p) n).support ⊆ _
      exact (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hp.slot))
    · evt [hp, b, cellNet]
      funext y
      simp only [raw, b, script, word, form, Charge.word, eval_single]
      change _ = n • (K.val * (c.tube (c.port (c.slot p))).phase y)
      rw [hp.port, zsmul_eq_mul]; rfl
  · obtain ⟨l, g, b⟩ := s.of_spot h.spot
    refine ⟨g, ?_, ?_⟩
    · evt [h.valid, l, g] with h l g
      rw [g] at h
      simpa [Supported, word, Charge.word, Cell.slots, l] using h.2.1
    · evt [g, b]; rw [g, b]; rfl

lemma here (l : Live r x) : Ev (r.AtVertex board c.vertex) :=
  let ⟨_, t⟩ := l; (s.role t.copy).here

lemma supp (l : Live r x) : Ev (Supported c (word c r)) :=
  let ⟨_, t⟩ := l; (s.role t.copy).supp

lemma phase (l : Live r x) : Ev (carrier.phase r =ᶠ[𝓝 x] script c (word c r)) := by
  obtain ⟨_, t⟩ := l
  evrw [← (s.role t.copy).raw_eq]
  exact t.phase

lemma harmonic (h : K.Allowed carrier (.harm p n) x) :
    Ev (c.Has p) ∧ Foot (-a) p (c.birthEp p) x ∧
    Ev (carrier.phase (.harm p n) =ᶠ[𝓝 x] raw (.harm p n) (c.birthEp p)) := by
  obtain ⟨i, t⟩ := allowed_copy h
  have f := t.foot widths
  obtain ⟨hp, b⟩ := s.of_strip (f.toStrip.mono widths)
  evrw [← b]
  exact ⟨hp, f, (t.live h.mem).phase⟩

lemma mixed (h : K.Allowed carrier (.mixed v w) x) :
    Ev (c.leg = none) ∧ Ev (v = c.vertex) ∧ Spot (-a) c.vertex c.ep x := by
  obtain ⟨i, t⟩ := allowed_copy h
  have sp := t.spot
  obtain ⟨l, g, b⟩ := s.of_spot (sp.mono widths)
  evrw [g, b] at sp
  exact ⟨l, g, sp⟩

lemma support (h : Ev (Supported c w)) : Ev (w.support ⊆ board.slots c.vertex) := by
  evt [s.ok, h, cellNet] with a b n; exact b.trans a.slots_sub

lemma enabled (h : K.Allowed carrier r x) : Enabled c x (word c r) where
  supp := s.supp (live h)
  tight := by simpa only [word, Charge.mass_word] using (allowed_iff.mp h).2.1
  foot {k} hk := by
    have hp := slot_has s.ok (slots (s.supp (live h)) hk)
    revert h hk
    rcases split_charge r with e | ⟨p, n, e⟩ | ⟨_, _, e⟩ <;> evrw [e] <;> intro h hk
    · simp [word, Charge.word, Ev.const_iff] at hk
    · obtain ⟨g, f, -⟩ := s.harmonic h
      have t : Ev (k = c.slot p) := by
        evt [hk]; exact Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
      evrw [t, port_slot g]
      exact f
    · exact ((s.mixed h).2.2.walk (visit_slot hp) le_rfl widths).1

-- Off width vertex: enabled nonempty words must be singletons,
-- otherwise we'd have width vertex proximity by slot contact.

lemma single_away (away : ¬ Spot (-a) c.vertex c.ep x)
    (h : Enabled c x w) {k : ℋ Addr} (hk : Ev (k ∈ w.support)) :
    Ev (w = single k (w k)) := by
  have e : Ev (∀ l ∈ w.support, k = l) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro l hl
    by_contra ne
    have t : Ev (c.port k ≠ c.port l) := by
      evt [Ev.not_iff.mpr ne, slots h.supp hk, slots h.supp hl, s.ok, cellNet] with n a b o net
      intro e; apply n; rw [← o.slot a, e, o.slot b]
    obtain ⟨_, _, sp, -⟩ := (h.foot hk).toStrip.contact (h.foot hl).toStrip le_rfl widths
      (by evt [t]; simp [t])
    obtain ⟨_, g, b⟩ := s.of_spot (sp.mono widths)
    evrw [g, b] at sp
    exact away sp
  evt [e]
  exact Finsupp.support_subset_singleton.mp fun l hl => Finset.mem_singleton.mpr (e l hl).symm

-- Read an enabled word back as an allowed charge.

lemma cast (h : Enabled c x w) : K.Allowed carrier (.ofWord board book c.vertex w) x := by
  have t := s.support h.supp
  by_cases g : Spot (-a) c.vertex c.ep x
  · apply g.allow
    · evt [book_wf, s.vertex, t] with b v t
      exact (b.ofWord_spec v t).1
    · exact (h.tight.const_mul 6).smaller (by
        evt [book_wf, s.vertex, t] with b v t
        exact b.length_ofWord v t)
    · evt [book_wf, s.vertex, t] with b v t
      exact (b.ofWord_spec v t).2.1
  rcases evsplit (w = 0) with e | ne
  · have r : Ev (Charge.ofWord board book c.vertex w = .lf) := by
      evt [book_wf, s.vertex, e] with b v e; rw [e]; exact b.ofWord_zero v
    evrw [r]; exact low x
  have ex : Ev (∃ k, k ∈ w.support) := by
    evt [ne]; exact Finset.nonempty_iff_ne_empty.mpr (mt Finsupp.support_eq_empty.mp ne)
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp ex
  have e := s.single_away g h hk
  have r : Ev (Charge.ofWord board book c.vertex w = .harmonic (c.port k) (w k)) := by
    evt [book_wf, s.vertex, e, t, hk] with b v e t hk
    conv => lhs; rw [e]
    exact b.ofWord_single v (t hk) _
  evrw [r]
  refine (h.foot hk).harmonic (h.tight.smaller ?_)
  evt [e]
  conv => rhs; rw [e, mass_single]

lemma merge_keys {r' : ℋ Charge} (h : K.Allowed carrier r x) (h' : K.Allowed carrier r' x) :
    ∃ u : ℋ Charge, K.Allowed carrier u x ∧ Ev (c.key u = c.key r + c.key r') := by
  have e := (s.enabled h).add (s.enabled h')
  refine ⟨_, s.cast e, ?_⟩
  evt [book_wf, s.vertex, s.support e.supp] with b v t
  unfold Cell.key
  rw [(b.ofWord_spec v t).2.2, Recipe.proj_add]; rfl

end Stage

end

/-! Other support and counting lemmas. -/

lemma flip_mem (h : Ev (r ∈ carrier.charges)) : Ev (r.flip ∈ carrier.charges) := by
  evt [h]; simpa [mem_charges] using h

lemma flip (h : K.Allowed carrier r x) : K.Allowed carrier r.flip x := by
  simpa [allowed_iff, carrier_radius_flip] using h

variable [Incidence]

lemma output_small : Fifth.Small board.outputs.card :=
  ports_small.mono (by evt []; exact Finset.card_le_card Finset.subset_union_right)

lemma vertex_small : Fifth.Small board.vertices.card := by
  have t : Fifth.Small (board.gates.card + 1 + 1) := by
    have := gates_small
    unfold Fifth.Small at *
    push_cast; dominance!
  refine t.mono ?_
  evt []; unfold Board.vertices
  grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_image_le]

lemma count : Fifth.Small carrier.charges.card := by
  change Placement.card cutoff
  apply cutoff_good.count
  intro n
  have t : Fifth.Small (board.vertices.card * (board.outputs.card * 2 + 1) ^ n) := by
    have h := vertex_small
    have g := output_small
    unfold Fifth.Small at *
    push_cast; dominance!
  exact t.mono (by evt [book_wf] with b; exact Charge.card_bank_le b _)

lemma filter_gap : ∃ n : ℕ, Placement.filterGap n Nword := by
  obtain ⟨n, g⟩ := filters
  refine ⟨n, cutoff_good.filter n (fun m p hp => ?_)⟩
  obtain ⟨i, b, f⟩ := g p hp
  exact ⟨⟨i, by omega⟩, f.pq m, f.qr m, f.rs m, f.transv, f.thick⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo
