module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Planner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraft
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitPreliminary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Geometry and restoration of programs

This file proves the substance of the first transmission theorem
(`Ep.txPrep`), using the Planner and working under `TxBase`.
This is where we interface with the geometric exclusion arguments
for the wire layout. The main ingredients are:

* safety, geometry, and compactness of wires coming from programs,
  proved using local views (a cell at a time)
* the restoration theorem `Around.restored`: the cell data
  can be solved again to satisfy the exact constraints after a small
  geometric perturbation (new null polygon plus seed changes)
* nondegeneracy of pole motions in local variables in the form of
  the flexible construction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

noncomputable section

open Ep Filter Topology
open scoped Cache SpaceMemo

/-! ## Reading polygon data -/

theorem polygon_t (w : Wire) (G : Met) (i : ℕ) :
    (w.polygon G).t i = (w.leg i).t := by
  rfl

theorem polygon_pos (w : Wire) (G : Met) (i : ℕ) :
    (w.polygon G).pos i = ((w.leg i).before G).1 :=
  X.tail_cons _ _

theorem polygon_z (w : Wire) (G : Met) (i : ℕ) :
    (w.polygon G).z i = Ray.dir ((w.leg i).sweep G 1) :=
  Prod.ext (polygon_pos w G i) rfl

/-! ## Recentering limits -/

theorem converges_congr {l o : ℋ Leg} {v : Leg}
    (h : Leg.Converges l v) (e : Ev (l = o)) : Leg.Converges o v :=
  ⟨h.start.congr_ev (e.mono (congrArg Leg.start)),
   h.stop.congr_ev (e.mono (congrArg Leg.stop)),
   h.t.congr_ev (e.mono (congrArg Leg.t)),
   h.z.congr_ev (e.mono (congrArg Leg.z)),
   h.F.congr_ev (e.mono (congrArg Leg.F)),
   h.turn.congr_ev (e.mono (congrArg Leg.turn)),
   fun j => (h.kick j).congr_ev (e.mono (congrArg (fun a : Leg => a.kick j)))⟩

theorem converges_unique {l : ℋ Leg} {v u : Leg}
    (h : Leg.Converges l v) (g : Leg.Converges l u) : v = u := by
  cases v
  cases u
  exact Leg.mk.injEq .. |>.mpr ⟨tendsto_nhds_unique h.start g.start,
    tendsto_nhds_unique h.stop g.stop, tendsto_nhds_unique h.t g.t, tendsto_nhds_unique h.z g.z,
    tendsto_nhds_unique h.F g.F, tendsto_nhds_unique h.turn g.turn,
    funext fun j => tendsto_nhds_unique (h.kick j) (g.kick j)⟩

theorem recenter {l : ℋ Leg} {v : Leg} {a b : ℋ ℝ} {d : ℝ}
    (h : Leg.Converges (l.shift a) v) (hab : Cv (b - a) d) :
    Leg.Converges (l.shift b) (v.shift d) :=
  converges_congr (h.shift hab) (by evt []; rw [Leg.shift_shift, add_sub_cancel])

theorem recenter_time {l : ℋ Leg} {v : Leg} {a b : ℋ ℝ} {t : ℝ}
    (h : Leg.Converges (l.shift a) v) (ht : Cv (l.t + b) t) :
    Cv (b - a) (t - v.t) :=
  Cv.congr_ev (ht.sub h.t) (by evt []; exact add_sub_add_left_eq_sub ..)

theorem recenter_like {l o : ℋ Leg} {v u : Leg} {a b : ℋ ℝ}
    (h : Leg.Converges (l.shift a) v) (g : Leg.Converges (o.shift a) v)
    (h' : Leg.Converges (l.shift b) u) : Leg.Converges (o.shift b) u := by
  have e := recenter_time h h'.t
  rw [converges_unique h' (recenter h e)]
  exact recenter g e

theorem recenter_exists [Epoch] [TxBase]
    {l : ℋ Leg} {v : Leg} {a b : ℋ ℤ}
    (h : Leg.Converges (l.shift (mark a)) v) (hs : v.Short flatI district maxSpan)
    (ht : ordinary.Dom (l.t + mark b) 1) :
    ∃ u : Leg, Leg.Converges (l.shift (mark b)) u ∧ u.Short flatI district maxSpan := by
  obtain ⟨t, ct⟩ := ht.exists_cv
  let d := t-v.t
  have cv : Cv (mark b - mark a) d := recenter_time h ct
  have c : Cv (fun [_] => ((b-a : ℤ) : ℝ)) (d / Δ) :=
    Cv.congr_ev (cv.div_const Δ) (by
      evt []
      rw [← mark_sub]
      exact mul_div_cancel_right₀ _ Δ_pos.ne')
  obtain ⟨k, hk⟩ := c.mem_closed Int.isClosedEmbedding_coe_real.isClosed_range
    (by evt []; exact ⟨_, rfl⟩)
  have : mark k = d := (eq_div_iff Δ_pos.ne').mp hk
  rw [← this] at cv
  obtain ⟨_, reg⟩ := TxBase.ground.regular
  exact ⟨_, recenter h cv,
    hs.shift reg (TxBase.repeating k) (TxBase.periodic_district k)⟩

@[expose] public section

variable [Epoch]

/-! ## From blocks to wire geometry -/

namespace Program

variable [TxBase]

theorem Sound.short [Cur] {q : Program} {p : Port} (h : q.Sound p)
    (e : Env) {k} (hk : k < q.size) :
    (q.wire.leg k).Short stationI district maxSpan := by
  obtain ⟨i, n, c, hc, j, rfl⟩ := find_leg hk
  rw [hc.wire]
  obtain ⟨good, strict⟩ := h.works hc
  obtain ⟨_, reg⟩ := e.regular
  exact (good.short strict e.flowing j).shift reg (e.periodic _) (TxBase.periodic_district _)

theorem Sound.ok [Cur] {q : Program} {p : Port} (h : q.Sound p)
    (e : Env) : q.wire.Ok stationI where
  pos := h.pos
  ok _ hk := (h.short e hk).toOk
  stop _ hk := h.stop_eq hk

namespace Sound

variable [Cur] {q : Program} {p : Port} (h : q.Sound p) (g : q.Hits)
include h g

omit [TxBase] in
theorem input {k} (hk : k < q.size) : (q.wire.leg k).z = (q.anchor k).z := by
  obtain ⟨i, n, c, hc, j, rfl⟩ := find_leg hk
  rw [hc.wire, h.begin_anchor g hc j]
  rfl

omit [TxBase] in
theorem output (e : Env) {k} (hk : k < q.size) :
    (q.wire.leg k).out stationI = (q.anchor (k+1)).z := by
  obtain ⟨i, n, c, hc, j, rfl⟩ := find_leg hk
  rw [hc.wire, h.finish_anchor g hc j]
  obtain ⟨good, strict⟩ := h.works hc
  obtain ⟨_, reg⟩ := e.regular
  exact ((good.short strict e.flowing j).toOk.live.shift_out reg (e.periodic _)).trans
    (good.out e.flowing j)

omit [TxBase] in
theorem path (e : Env) :
    q.wire.Joined stationI ∧ q.wire.first.z = seatPose p ∧
      q.wire.last.out stationI = seatPose (board.dst p) := by
  have hpos : 0 < q.size := h.pos
  refine ⟨fun k hk => (h.output g e (Nat.lt_of_succ_lt hk)).trans (h.input g hk).symm,
    (h.input g hpos).trans (congrArg Endpt.z h.start_anchor), ?_⟩
  change (q.wire.leg (q.size-1)).out _ = _
  rw [h.output g e (Nat.sub_lt hpos Nat.one_pos), Nat.sub_add_cancel hpos, h.stop_anchor]
  rfl

end Sound

variable {q : ℋ Program} {p : ℋ Port}

namespace View

variable {i : ℋ ℕ} {n : ℕ} {c : ℋ (Cell txJ n)} {c₀ : Cell txJ n} (h : View q i c c₀)
include h

theorem tracks : Tracks stationMet (lay c c₀) :=
  h.limit.toGood.tracks ambient h.cv

theorem good : Ev (c.Good stationI district maxSpan ∧ c.mold.Strict) :=
  ambient.good_strict TxBase.ground.district h.tracks.close h.limit.toGood h.limit.strict

theorem leg (j : Fin n) : Leg.Converges (c.leg stationI j) (c₀.leg flatI j) :=
  h.tracks.leg_cv j

theorem short (j : Fin n) : (c₀.leg flatI j).Short flatI district maxSpan :=
  h.limit.toGood.short h.limit.strict ambient.limit j

theorem converges {k : ℋ ℕ} (j : Fin n) (hk : Ev (k = q.off i + j)) :
    Leg.Converges ((q.wire.leg k).shift (mark (-i))) (c₀.leg flatI j) := by
  refine converges_congr (h.leg j) ?_
  evt [h.here, hk] with hc hk
  rw [hk, hc.wire, Leg.shift_shift, mark_neg, add_neg_cancel, Leg.shift_zero]

end View

namespace Safe

variable (s : Safe q p)
include s

theorem sound : Ev (q.Sound p) := by
  have w : Ev q.Works :=
    s.patch_at (P := fun _ c => c.Good stationI district maxSpan ∧ c.mold.Strict)
      (fun _ _ _ _ => View.good)
  exact (s.fits.and w).mono fun h => ⟨h.1, h.2⟩

theorem compact {k : ℋ ℕ} (hk : Ev (k < q.size)) :
    ∃ (d : ℋ ℤ) (l : Leg),
      Leg.Converges ((q.wire.leg k).shift (mark d)) l ∧ l.Short flatI district maxSpan := by
  obtain ⟨i, n, c, c₀, h, j, e⟩ := s.find hk
  exact ⟨-i, _, h.converges j e, h.short j⟩

theorem stride : TxStride p q.wire where
  ok := (s.sound.and env).mono fun h => h.1.ok h.2
  start := s.sound.mono Sound.cut_first
  stop := s.sound.mono Sound.cut_last
  many m := (s.sound.and (s.many m)).mono fun h => h.2.trans h.1.count_le
  count := s.size
  short hk := by
    evt [s.sound, env, hk] with h e hk
    exact h.short e hk
  compact := s.compact
  limit hk ht := by
    obtain ⟨_, _, g, h⟩ := s.compact hk
    exact recenter_exists g h ht

end Safe

theorem Ideal.draft (h : Ideal q p) : TxDraft p q.wire :=
  let b := (h.toSafe.sound.and h.hits).and env
  let z := b.mono fun r => r.1.1.path r.1.2 r.2
  ⟨h.toSafe.stride, z.mono And.left, z.mono (fun r => r.2.1), z.mono (fun r => r.2.2)⟩

end Program
end

/-! ## Geometry of the restored programs

See `Program` for the construction. For now the polygon needn't be
close. Verify the incidence relations: rays from adjacent anchors
(`placed`) meet exactly at the specified vertex, with the specified
outgoing direction. In particular, if the restored program passes
the open checks (`Works`), we can read this geometry on the wire
(`Site.draws`).
-/

section

namespace Program

variable [Epoch]

section

variable [Cur]

structure Site (q : Program) (p : Port) (P : Polygon) : Prop where
  env : Env
  sound : q.Sound p
  hits : q.Hits
  pins : TxPins p q.size P

namespace Site

open Ray

variable {q : Program} {p : Port} {P : Polygon} (s : q.Site p P)
include s

theorem unit {k} (hk : k < q.size) : freq (P.z k) = 1 := s.pins.unit k hk

theorem flows {k} (hk : k < q.size) (r : ℝ) :
    Flows stationI 0 (P.t k) r (P.z k) :=
  s.env.flowing.flows _ _ (freq_pos.mp ((s.unit hk).symm ▸ one_pos))

variable [TxBase]

theorem anchor_ne {k} (hk : k ≤ q.size) : (q.anchor k).z.2 ≠ 0 := by
  cases k with
  | zero =>
    have h0 := s.sound.pos
    rw [← s.sound.input s.hits h0]
    exact (s.sound.short s.env h0).toOk.live.z_ne
  | succ k =>
    rw [← s.sound.output s.hits s.env hk]
    exact (s.sound.short s.env hk).toOk.out_ne

theorem outgoing {k} (hk : k < q.size) (r : X 2) :
    let e := q.placed P (k+1) r
    e.z.2 ≠ 0 ∧ dflow stationI e.time (P.t k) e.z = P.z k := by
  rcases (show k+1 ≤ q.size from hk).eq_or_lt with last | lt
  · rw [q.placed_end P (.inr last)]
    constructor
    · exact s.anchor_ne hk
    · rw [last, s.sound.stop_anchor]
      have hp := s.pins.last
      rw [← last, Nat.add_sub_cancel] at hp
      exact hp.symm
  · let a := q.anchor (k+1)
    let b := dflow stationI (P.t k) a.time (P.z k)
    let c := Real.exp ((q.trimSeed (k+1) r) 0) * freq a.z
    have cp : 0 < c := mul_pos (Real.exp_pos _) (freq_pos.mpr (s.anchor_ne hk))
    dsimp only
    have e : (q.placed P (k+1) r).z = dil c b := by
      rw [placed, newPose, ite_eq_right (not_or.mpr ⟨Nat.succ_ne_zero _, lt.ne⟩)]
      exact (dil_mul ..).symm
    have t (f : Endpt) (z : Pose) (u) : (Endpt.addSeed (f.cut, z) u).time = f.time := rfl
    rw [e, placed, t]
    have h := s.flows hk a.time
    refine ⟨freq_pos.mp (h.dsymm.to_dil cp).freq_start,
      (h.dsymm.dflow_dil cp).trans (h.dflow_symm.trans (dir_of_freq (s.unit hk)))⟩

theorem incoming {k} (hk : k < q.size) (r : X 2) :
    let e := q.placed P k r
    e.z.2 ≠ 0 ∧ (flow stationI 0 e.time (P.t k) e.z).1 = P.pos k := by
  cases k with
  | zero =>
    rw [q.placed_end P (.inl rfl)]
    constructor
    · exact s.anchor_ne hk.le
    · rw [s.sound.start_anchor]; exact s.pins.first.symm
  | succ k =>
    have k0 := Nat.lt_of_succ_lt hk
    obtain ⟨ne, eqn⟩ := s.outgoing k0 r
    let e := q.placed P (k+1) r
    have tr := (s.env.flowing.flows e.time (P.t k) ne).dflow_change
      (s.env.flowing.flows _ (P.t (k+1)) ne)
    rw [eqn] at tr
    have tr1 := congrArg Prod.fst tr.symm
    exact ⟨ne, tr1.trans (s.pins.edge _ hk).symm⟩

variable {i n : ℕ} {c : Cell txJ n} (hc : q.At i c)
include hc

omit [TxBase] in
theorem replant_placed (j : Fin (n+1)) (r : X 2) :
    q.replant P i c j r = (q.placed P (q.off i + j) r).shift (mark (-i)) := by
  rw [← s.sound.planted P hc, Endpt.shift_shift, mark_neg, add_neg_cancel, Endpt.shift_zero]

theorem row_in (j : Fin n) (r : X 2) :
    let a := q.replant P i c j.castSucc r
    a.z.2 ≠ 0 ∧ (flow stationI 0 a.time (q.rewriteSpot P i c j).1 a.z).1 =
      P.pos (q.off i + j) := by
  have e : (q.rewriteSpot P i c j).1 = P.t (q.off i + j) + mark (-i) := by rw [mark_neg]; rfl
  dsimp only
  rw [s.replant_placed hc, e, Endpt.shift_time, flow_periodic (s.env.periodic _)]
  exact s.incoming (hc.bound j) r

theorem row_out (j : Fin n) (r : X 2) :
    let b := q.replant P i c j.succ r
    b.z.2 ≠ 0 ∧ dflow stationI b.time (q.rewriteSpot P i c j).1 b.z =
      P.z (q.off i + j) := by
  have e : (q.rewriteSpot P i c j).1 = P.t (q.off i + j) + mark (-i) := by rw [mark_neg]; rfl
  dsimp only
  rw [s.replant_placed hc, e, Endpt.shift_time, dflow_periodic (s.env.periodic _)]
  exact s.outgoing (hc.bound j) r

end Site

variable {q : Program} {i n : ℕ} {c : Cell txJ n}

theorem At.restored (h : q.At i c) (P : Polygon) (u : Seed) :
    (q.restored P u).At i (q.restoredCell P i c u) :=
  h.edit (q.rewriteSeam P u) (fun i c => q.restoredCell P i c u)

theorem At.flex (h : q.At i c) (P : Polygon) (j : Fin n) :
    q.flex P (q.off i + j) = q.pair P i c j :=
  h.flatten (fun i c => q.pair P i c) default j

theorem Site.draws [TxBase] {p : Port} {P : Polygon} (s : q.Site p P)
    (u : Seed) (w : (q.restored P u).Works) :
    (q.restored P u).wire.Draws stationI P (q.flex P) u := by
  suffices ∀ k < q.size,
      let l := (q.restored P u).wire.leg k
      l.event stationI = P.x k ∧
      momDir (l.sweep stationI 1).2 = P.p k ∧
      momDir (l.ruling stationI) = q.flex P k (u k, u (k+1))
    from ⟨fun k h => (this k h).1, fun k h => (this k h).2.1,
      fun k h => (this k h).2.2⟩
  obtain ⟨_, reg⟩ := s.env.regular
  intro k hk
  obtain ⟨i, n, c, hc, j, rfl⟩ := find_leg hk
  let k := q.off i + j.val
  let c' := q.restoredCell P i c u
  let l := c'.leg stationI j
  have eqn : (q.restored P u).wire.leg k = l.shift (mark i) :=
    (hc.restored P u).wire j
  obtain ⟨good, strict⟩ := w (hc.restored P u)
  have live : l.Live stationI := (good.short strict s.env.flowing j).toOk.live
  dsimp only
  rw [hc.flex, eqn, live.shift_event reg (s.env.periodic i),
    live.shift_sweep reg (s.env.periodic i), live.shift_ruling reg (s.env.periodic i)]
  refine ⟨?_, ?_, ?_⟩
  · have pos : (l.before stationI).1 = P.pos k := (s.row_in hc j (u k)).2
    have t : l.t = P.t k - mark i := rfl
    change X.cons l.t _ + _ = P.x k
    rw [pos, t]
    funext i'
    refine Fin.cases ?_ (fun j' => ?_) i' <;> simp [Polygon.t, Polygon.pos]
    rfl
  · have : (l.sweep stationI 1).2 = (c'.block.cast j).q :=
      good.sweep s.env.flowing j
    rw [this]
    exact congrArg Prod.snd (s.row_out hc j (u (k+1))).2
  · rfl

end

/-! ## Convergence in restoration

Now return to families; `Around` includes infinitesimal proximity
of the polygon. First show that cut pose updates (`newPose`)
are infinitesimal changes. At interior cuts, this is a consequence
of convergence for the metric, wire and flow, after recentering
at the preceding leg (`rewrite_inside`). Recall this leg could
be in a different cell!

So in local views we can pass to the limit directly for the anchors,
hence for replanted blocks (still with original kicks).
-/

open Ray

structure Around (q : ℋ Program) (p : ℋ Port) (P : ℋ Polygon) : Prop where
  ideal : Ideal q p
  pins : Ev (TxPins p q.size P)
  near : Polygon.Near P (q.wire.polygon stationI) q.size

omit [Epoch] in
theorem cv_from_difference {A : Type} [NormedAddCommGroup A] {x y : ℋ A} {z : A}
    (h : Cv x z) (d : Cv (y - x) 0) : Cv y z := by
  rw [← zero_add z]
  exact Cv.congr_ev (d.add h) (by evt []; exact sub_add_cancel ..)

theorem mask (q : ℋ Program) (k : ℋ ℕ) :
    ∃ L : X 2 →L[ℝ] X 2, Ev (∀ x, q.trimSeed k x = L x) ∧
      (Ev (0 < k ∧ k < q.size) → ∀ x, L x = x) := by
  by_cases h : Ev (k = 0 ∨ k = q.size)
  · refine ⟨0, ?_, fun hk => ?_⟩
    · evt [h]
      intro x
      rw [trimSeed, ite_eq_left h]
      rfl
    · exact False.elim ((Ev.not_iff.mp <| h.mono fun h => by omega) hk)
  · refine ⟨.id ℝ _, ?_, fun _ _ => rfl⟩
    evt [Ev.not_iff.mpr h] with h
    intro x
    rw [trimSeed, ite_eq_right h]
    rfl

variable [TxBase]

theorem cv_flow {s t : ℋ ℝ} {s₀ t₀ : ℝ} {z : ℋ Pose} {z₀ : Pose}
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀) (ne : z₀.2 ≠ 0) :
    Cv (flow stationI 0 s t z) (flow flatI 0 s₀ t₀ z₀) :=
  (ambient.flowMap ne).close (a := lay (s, t, z) (s₀, t₀, z₀))
    (hs.prodMk_nhds (ht.prodMk_nhds hz))

theorem cv_dflow {s t : ℋ ℝ} {s₀ t₀ : ℝ} {z : ℋ Pose} {z₀ : Pose}
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀) (ne : z₀.2 ≠ 0) :
    Cv (dflow stationI s t z) (dflow flatI s₀ t₀ z₀) :=
  (cv_flow hs ht hz ne).post (dir_reg (freq_pos.mp
    (ambient.limit.flows s₀ t₀ ne).freq_pos)).continuousAt

namespace Around
variable {q : ℋ Program} {p : ℋ Port} {P : ℋ Polygon} (a : Around q p P)
include a

theorem site : Ev (q.Site p P) := by
  evt [a.pins, a.ideal.toSafe.sound, a.ideal.hits, env] with f s h e
  exact ⟨e, s, h, f⟩

omit [TxBase] in
theorem bend_time {k : ℋ ℕ} (hk : Ev (k < q.size)) :
    Cv (P.t k - (q.wire.leg k).t) 0 := by
  have h := tendsto_pi_nhds.mp (a.near.x hk) 0
  refine Cv.congr_ev h ?_
  evt []
  change P.t k - (q.wire.polygon stationI).t k = _
  rw [polygon_t]

omit [TxBase] in
theorem pose {k : ℋ ℕ} (hk : Ev (k < q.size)) :
    Cv (P.z k - dir ((q.wire.leg k).sweep stationI 1)) 0 := by
  have h := ((a.near.x hk).post X.continuous_tail.continuousAt).prodMk_nhds (a.near.p hk)
  refine Cv.congr_ev h ?_
  evt []
  rw [← polygon_z]
  rfl

theorem rewrite_inside {k : ℋ ℕ} (hk : Ev (k+1 < q.size)) :
    Cv (q.newPose P (k+1) - (q.anchor (k+1)).z) 0 := by
  have h₀ := hk.mono fun h => Nat.lt_of_succ_lt h
  obtain ⟨d, l, c, short⟩ := a.ideal.toSafe.compact h₀
  let z := dir (l.sweep flatI 1)
  let f := short.toOk.outgoing
  have new_start : Cv (P.z k) z := by
    have t : Cv ((q.wire.leg k).sweep stationI 1) (l.sweep flatI 1) := by
      refine (c.sweep TxBase.climate short.toOk.live cv_const).congr_ev ?_
      evt [a.site, h₀] with s h
      obtain ⟨_, reg⟩ := s.env.regular
      rw [(s.sound.short s.env h).toOk.live.shift_sweep reg (s.env.periodic d)]
    exact cv_from_difference
      (t.post (dir_reg (short.toOk.live.sweep_ne 1)).continuousAt) (a.pose h₀)
  let w := l.out flatI
  have old : Cv (q.anchor (k+1)).z w := by
    refine (c.out TxBase.climate short.toOk.live).congr_ev ?_
    evt [a.site, h₀] with s h
    obtain ⟨_, reg⟩ := s.env.regular
    exact ((s.sound.short s.env h).toOk.live.shift_out reg (s.env.periodic d)).trans
      (s.sound.output s.hits s.env h)
  have c₁ : Cv (P.t k + mark d) l.t := by
    refine cv_from_difference c.t ((a.bend_time h₀).congr_ev ?_)
    evt []
    exact (add_sub_add_right_eq_sub ..).symm
  have c₂ : Cv ((q.anchor (k+1)).time + mark d) l.stop := by
    refine c.stop.congr_ev ?_
    evt [a.site, h₀] with s h
    rw [← (s.sound.leg_times h).2]
    rfl
  have new_dir : Cv (dflow stationI (P.t k) (q.anchor (k+1)).time (P.z k)) (dir w) := by
    rw [show dir w = dflow flatI l.t l.stop z from f.dflow_dir.symm]
    refine (cv_dflow c₁ c₂ new_start (dir_ne (short.toOk.live.sweep_ne 1))).congr_ev ?_
    evt [env] with e
    rw [dflow_periodic (e.periodic _)]
  have new : Cv (q.newPose P (k+1)) w := by
    rw [← dil_dir w]
    have old_freq := old.post (freq_reg short.toOk.out_ne).continuousAt
    refine (Cv.post (old_freq.prodMk_nhds new_dir) (dil_reg _ _).continuousAt).congr_ev ?_
    evt [hk]
    rw [newPose, ite_eq_right (not_or.mpr ⟨Nat.succ_ne_zero _, hk.ne⟩)]
    rfl
  rw [← sub_self w]
  exact new.sub old

theorem rewrite_delta {k : ℋ ℕ} (hk : Ev (k ≤ q.size)) :
    Cv (q.newPose P k - (q.anchor k).z) 0 := by
  by_cases endpt : Ev (k = 0 ∨ k = q.size)
  · refine cv_const.congr_ev ?_
    evt [endpt]
    rw [newPose, ite_eq_left endpt, sub_self]
  · let m : ℋ ℕ := k-1
    have e : Ev (m+1 = k ∧ m+1 < q.size) := by
      evt [Ev.not_iff.mpr endpt, hk] with h hk
      unfold m
      omega
    refine (a.rewrite_inside (e.mono And.right)).congr_ev ?_
    evt [e]
    rw [e.1]

variable {i : ℋ ℕ} {n : ℕ} {c : ℋ (Cell txJ n)} {c₀ : Cell txJ n} (h : View q i c c₀)
include h

omit [TxBase] in
theorem spot (j : Fin n) : Cv (q.rewriteSpot P i c j) (c₀.mold.spot j) := by
  have old : Cv (c.mold.spot j) (c₀.mold.spot j) :=
    tendsto_pi_nhds.mp h.cv.fst_nhds.fst_nhds.fst_nhds.snd_nhds j
  have hk := h.here.mono fun hc => hc.bound j
  refine (cv_from_difference old.fst_nhds
    ((a.bend_time hk).congr_ev ?_)).prodMk_nhds old.snd_nhds
  evt [h.here] with hc
  rw [hc.wire j]
  change _ - ((c.mold.spot j).1 + _) = P.t _ - _ - _
  abel

omit [TxBase] a in
theorem bound (j : Fin (n+1)) : Ev (q.off i + j ≤ q.size) := by
  evt [h.here] with hc
  exact (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _).trans
    (hc.off_succ ▸ shiftBy_mono hc.lt)

omit [TxBase] a in
theorem old_anchor (j : Fin (n+1)) : Cv (c.block.anchor j) (c₀.block.anchor j) := by
  have m : Cv c.mold c₀.mold := h.cv.fst_nhds.fst_nhds
  have moves : Cv c.block.motions c₀.block.motions := h.cv.snd_nhds.fst_nhds.fst_nhds
  have cut (j : Fin (n+1)) : Cv (c.mold.cut j) (c₀.mold.cut j) :=
    tendsto_pi_nhds.mp m.fst_nhds.fst_nhds j
  induction j using Fin.lastCases with
  | last =>
    simp only [Block.anchor_last]
    exact (cut _).prodMk_nhds m.snd_nhds.snd_nhds
  | cast j =>
    simp only [Block.anchor_start]
    exact (cut _).prodMk_nhds (tendsto_pi_nhds.mp moves j).fst_nhds

theorem anchor (j : Fin (n+1)) : Cv (q.rewriteAnchor P i c j) (c₀.block.anchor j) := by
  have hk := bound h j
  have old := old_anchor h j
  have z : Cv (q.rewriteAnchor P i c j).z (c₀.block.anchor j).z := by
    refine cv_from_difference old.snd_nhds ((a.rewrite_delta hk).congr_ev ?_)
    evt [a.site, h.here] with s hc
    rw [s.sound.anchor_slot s.hits hc]
    rfl
  exact old.fst_nhds.prodMk_nhds z

theorem replant (j : Fin (n+1)) {r : ℋ (X 2)} (hr : Cv r 0) :
    Cv (q.replant P i c j r) (c₀.block.anchor j) := by
  have t : Cv (q.trimSeed (q.off i + j) r) 0 := by
    obtain ⟨L, e, _⟩ := mask q (q.off i + j)
    have cv := hr.post L.continuous.continuousAt
    rw [map_zero] at cv
    exact cv.congr_ev (e.mono fun e => (e _).symm)
  rw [← Endpt.addSeed_zero (c₀.block.anchor j)]
  have m := Reg.id (k := 1) (x := (c₀.block.anchor j, (0 : X 2)))
  exact Cv.post (f := fun x : Endpt × X 2 => x.1.addSeed x.2) ((a.anchor h j).prodMk_nhds t)
    (m.fst.addSeed m.snd).cat.continuousAt

variable {u : ℋ Seed} (hu : Seed.Tiny u q.size)
include hu

theorem seeded (j : Fin (n+1)) : Cv (q.seeded P i c u j) (c₀.block.anchor j) :=
  a.replant h j (hu _ (bound h j))

end Around
end Program
end

section

namespace Program

open Ray
variable [Epoch] [TxBase]

variable {q : ℋ Program} {p : ℋ Port} {P : ℋ Polygon} {i : ℋ ℕ}
  {n : ℕ} {c : ℋ (Cell txJ n)} {c₀ : Cell txJ n}

namespace Around

variable (a : Around q p P) (h : View q i c c₀)
include a h

theorem meet (u : ℋ Seed) :
    Ev (∀ j : Fin n, Meet stationI (q.seeded P i c u j.castSucc)
      (q.seeded P i c u j.succ) (q.rewriteSpot P i c j).1) := by
  evt [a.site, h.here] with s hc
  intro j
  obtain ⟨f, eq₁⟩ := s.row_in hc j (u (q.off i + j.castSucc))
  obtain ⟨b, eq₂⟩ := s.row_out hc j (u (q.off i + j.succ))
  have pos := congrArg Prod.fst eq₂
  exact ⟨f, b, eq₁.trans pos.symm⟩

theorem matched (u : ℋ Seed) :
    Ev ((q.replanted P i c u).block.Joined stationI ∧
      (q.replanted P i c u).block.angles = 0) := by
  evt [a.meet h u, env] with m e
  exact ⟨runBlock_joined e.flowing m, rfl⟩

variable {u : ℋ Seed} (hu : Seed.Tiny u q.size)
include hu

theorem replantedBlock :
    Cv (q.replanted P i c u).block c₀.block := by
  rw [← h.limit.exact.rebuild ambient.limit]
  change Cv (runBlock stationI (q.seeded P i c u) (q.rewriteSpot P i c)) _
  have v := a.seeded h hu
  have m : Cv (q.replanted P i c u).mold (runBlock flatI c₀.block.anchor c₀.mold.spot).mold :=
    ((tendsto_pi_nhds.mpr fun j => (v j).fst_nhds).prodMk_nhds
      (tendsto_pi_nhds.mpr (a.spot h))).prodMk_nhds
        ((v 0).snd_nhds.prodMk_nhds (v (Fin.last _)).snd_nhds)
  have t (j : Fin n) :
      Cv (q.replanted P i c u |>.block.motions j)
        ((runBlock flatI c₀.block.anchor c₀.mold.spot).motions j) := by
    have endCv := v j.succ
    exact (v j.castSucc).snd_nhds.prodMk_nhds
      (cv_flow endCv.fst_nhds.fst_nhds (a.spot h j).fst_nhds endCv.snd_nhds
        (h.limit.exact.meet ambient.limit j).last).snd_nhds
  exact m.prodMk_nhds ((tendsto_pi_nhds.mpr t).prodMk_nhds tendsto_const_nhds)

theorem replantedCell : Cv (q.replanted P i c u) c₀ :=
  let b := a.replantedBlock h hu
  (b.fst_nhds.prodMk_nhds h.cv.fst_nhds.snd_nhds).prodMk_nhds
    (b.snd_nhds.prodMk_nhds h.cv.snd_nhds.snd_nhds)

end Around

/-! ## Restored programs are ideal

After replanting (including seeds), pose joining is exact and only
the kick equations need to be solved. Do this using the kick rank
in the limit cell and the convergence of the equation maps.
Near-minimizing correction distance makes the choices internal
(`rekick` in `Program`) while retaining convergence.
-/

omit [TxBase] in
theorem rekick_spec [Cur] (c : Cell txJ n) (k : Kicks txJ n)
    (h : c.kickRead stationI k = 0) :
    c.kickRead stationI (rekick c) = 0 ∧
    dist (rekick c) c.kicks ≤ dist k c.kicks + K.val⁻¹ := by
  let P (y : Kicks txJ n) := c.kickRead stationI y = 0 ∧
    ∀ z, c.kickRead stationI z = 0 → dist y c.kicks ≤ dist z c.kicks + K.val⁻¹
  have ex : ∃ y, P y := by
    let s := (fun y => dist y c.kicks) '' {y | c.kickRead stationI y = 0}
    have hs : s.Nonempty := ⟨_, k, h, rfl⟩
    have bd : BddBelow s := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, l⟩ := exists_lt_of_csInf_lt hs
      (lt_add_of_pos_right (sInf s) (inv_pos.mpr K.pos))
    exact ⟨y, hy, fun z hz =>
      l.le.trans (add_le_add_left (csInf_le bd ⟨z, hz, rfl⟩) _)⟩
  have p : P (rekick c) := Classical.epsilon_spec ex
  exact ⟨p.1, p.2 k h⟩

theorem rekick_ok (h : c₀.Ideal flatI district maxSpan) (cv : Cv c c₀)
    (m : Ev (c.block.Joined stationI ∧ c.block.angles = 0)) :
    Cv (c.setKicks (rekick c)) c₀ ∧
    Ev ((c.setKicks (rekick c)).Ideal stationI district maxSpan) := by
  have t : Tracks stationMet (lay c c₀) := h.toGood.tracks ambient cv
  have z : Cv (0 : ℋ (Tests txJ)) (c₀.read flatI).2 := h.hit.symm ▸ cv_const
  obtain ⟨k, hk, e⟩ := t.kickRead.solve h.kick_rank z
  have p := e.mono (rekick_spec c k)
  have w : Cv c.kicks c₀.kicks := cv.snd_nhds.snd_nhds
  have r : Cv (rekick c) c₀.kicks := by
    have f : Cv K.val⁻¹ 0 := tendsto_inv_atTop_zero.comp K.tendsto
    have d := (hk.dist w).add f
    rw [dist_self, zero_add] at d
    exact w.congr_dist (squeeze_zero' (Ev.all dist_nonneg)
      (p.mono fun hp => (dist_comm ..).trans_le hp.2) d)
  have v : Close (lay (c.setKicks (rekick c)) c₀) :=
    cv.fst_nhds.prodMk_nhds (cv.snd_nhds.fst_nhds.prodMk_nhds r)
  refine ⟨v, ?_⟩
  evt [ambient.good_strict TxBase.ground.district v h.toGood h.strict, m, p] with g m p
  refine ⟨g.1, g.2, Prod.ext (Prod.ext m.1 ?_) p.1⟩
  funext i
  change Real.sin (c.block.angles i) = 0
  rw [m.2, Pi.zero_apply, Real.sin_zero]

namespace Around
variable (a : Around q p P) {u : ℋ Seed} (hu : Seed.Tiny u q.size)
include a hu

theorem view (h : View q i c c₀) :
    View (q.restored P u) i (q.restoredCell P i c u) c₀ where
  here := h.here.mono fun hc => hc.restored P u
  cv := (rekick_ok h.limit (a.replantedCell h hu) (a.matched h u)).1
  limit := h.limit

theorem restored : Ideal (q.restored P u) p :=
  a.ideal.restore P u fun _ _ _ _ h =>
    rekick_ok h.limit (a.replantedCell h hu) (a.matched h u)

theorem draws : Ev ((q.restored P u).wire.Draws stationI P (q.flex P) u) := by
  evt [a.site, (a.restored hu).hits] with s h
  exact s.draws u h.works

theorem restore_near {k : ℋ ℕ} {s : ℋ ℝ} {l : Leg} (hk : Ev (k < q.size))
    (hl : Leg.Converges ((q.wire.leg k).shift s) l) :
    Leg.Converges (((q.restored P u).wire.leg k).shift s) l := by
  obtain ⟨i, n, c, c₀, h, j, e⟩ := a.ideal.toSafe.find hk
  exact recenter_like (h.converges j e) ((a.view hu h).converges j e) hl

end Around

end Program
end

/-! ## Freedom of the rulings

After restoration the pole directions at any vertex depend on
only the two adjacent seeds. For their jets use the formula from
one replanted block (`fan` in `Casting`), except for masking
out the seed corresponding to an extremity of the wire. The
masked-out block doesn't need rank.
-/

section

namespace Program

variable [Epoch]

omit [Epoch] in
theorem flexible_mask {f : 𝕊 Flex} (h : Flexible f) {k n : ℋ ℕ}
    (L R : X 2 →L[ℝ] X 2)
    (hL : Ev (0 < k) → ∀ x, L x = x) (hR : Ev (k+1 < n) → ∀ x, R x = x)
    {g : ℋ Flex} (e : Ev (g = fun u => row f (L u.1, R u.2))) :
    Flex.Regular g k n := by
  let T := L.prodMap R
  have m := map_zero T
  have d : fderiv ℝ (tip f ∘ T) 0 = (fderiv ℝ (tip f) 0).comp T := by
    refine (HasFDerivAt.comp 0 ?_ T.hasFDerivAt).fderiv
    rw [m]
    exact (h.reg.cat.diff (by decide)).hasFDerivAt
  refine ⟨tip f ∘ T, ?_, ?_, ?_⟩
  · suffices Reg 2 (lay g (tip f ∘ T)) 0 from fun _ => this.jet
    have good : Reg 2 (fun u => f (T u)) 0 :=
      (Reg.fixed T.contDiff.contDiffAt).chain (by
        change Reg 2 f (T 0)
        rw [m]
        exact h.reg)
    exact good.congr
      (fun _ _ => e.mono fun he => EventuallyEq.of_eq he) .rfl
  · intro hk v
    rw [d, ContinuousLinearMap.comp_apply, show T (v, 0) = (v, 0) from
      Prod.ext (hL hk v) (map_zero R)]
    exact h.left v
  · intro hk v
    rw [d, ContinuousLinearMap.comp_apply, show T (0, v) = (0, v) from
      Prod.ext (map_zero L) (hR hk v)]
    exact h.right v

variable {q : ℋ Program}

variable [TxBase]

theorem Around.flex_regular {p : ℋ Port} {P : ℋ Polygon}
    (a : Around q p P) {k : ℋ ℕ} (hk : Ev (k < q.size)) :
    Flex.Regular (q.flex P k) k q.size := by
  obtain ⟨i, n, c, c₀, h, j, hj⟩ := a.ideal.toSafe.find hk
  obtain ⟨L, eL, hL⟩ := mask q k
  obtain ⟨R, eR, hR⟩ := mask q (k+1)
  let A (m : Fin (n+1)) : 𝕊 Endpt :=
    lay (q.rewriteAnchor P i c m) (c₀.block.anchor m)
  let S : 𝕊 Spot := lay (q.rewriteSpot P i c j) (c₀.mold.spot j)
  let f : 𝕊 Flex := fan stationMet (A j.castSucc) (A j.succ) S

  have hf : Flexible f := by
    have ex := h.limit.exact
    refine fan_flexible ambient
      (a.anchor h j.castSucc) (a.anchor h j.succ) (a.spot h j)
      (ex.meet ambient.limit j) ?_
    exact (ex.eq_cast ambient.limit j).symm ▸ ex.sound j
  refine flexible_mask hf L R
    (fun h => hL (h.and hk)) (fun h => hR (h.mono fun h => ⟨Nat.succ_pos _, h⟩)) ?_
  evt [eL, eR, hj, h.here] with eL eR hj hc
  rw [hj, hc.flex]
  rw [hj] at eL eR
  rw [Nat.add_assoc] at eR
  funext u
  rw [pair, Program.replant, Program.replant]
  simp only [Fin.val_castSucc, Fin.val_succ, eL, eR]
  rfl

end Program
end

/-! ## Assembling the first transmission theorem from a planning lemma -/

variable [Epoch] [TxBase]

private theorem around {p : ℋ Port} {P : ℋ Polygon}
    (hp : Ev (board.IsWire p)) (ok : TxPolyOK p P) :
    Program.Around (template p) p P where
  ideal := planned p (TxBase.active hp)
  pins := ok.pins
  near := ok.near

public theorem restored {p : ℋ Port} {P : ℋ Polygon} {u : ℋ Seed}
    (hp : Ev (board.IsWire p)) (ok : TxChoiceOK p P u) :
    Program.Ideal ((template p).restored P u) p :=
  (around hp ok.toTxPolyOK).restored ok.tiny

public theorem prepared : TxPrep where
  metric := TxBase.climate
  periodic j := TxBase.periodic.mono fun r => r j
  temp hp := (planned _ (TxBase.active hp)).draft
  restored hp ok :=
    let a := around hp ok.toTxPolyOK
    ⟨(restored hp ok).draft, Ev.all rfl,
      a.draws ok.tiny, fun _ _ hk hl => a.restore_near ok.tiny hk hl⟩
  regular hp ok hk := (around hp ok).flex_regular hk

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
