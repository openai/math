module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysScanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensCaptureAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitMatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysTravel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrialAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGateBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

-- internal

/-!
# Sharp capture at the first lens of a thin wire

A path from gate to gate must make a genuine turn at the first lens.
Otherwise omit this lens from the coarse scene; the path still scans
and is now impossible by itinerary analysis. Apply thin-wire angular
capture (ELens.10) to the regularized path: to turn, the starting
direction has to be sharply close to the entrance pose.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open Kit Ep

@[expose] public section

class Capture [Epoch] : Prop where
  sharp {x y : ℋ Node} {ε : ℋ ℝ} {p : ℋ Port} {a : ℋ Addr} {i j : ℋ ℤ}
      (h : Ev (Fine (ER.tensor g0) (work 55) ε x y))
      (small : K.Bd (-1000 * Ep.p) ε)
      (duration : K.Bd 0 (y.t - x.t))
      (wire : Ev (board.IsWire p)) (thin : Ev (¬ board.thick p))
      (ha : Ev (a ∈ board.gates)) (ne : Ev ((p.gate, i) ≠ (a, j)))
      (hx : H.Bd (-0.99) (x.pt - (sillAt p.gate i).x))
      (hy : ¬ K.Lo 0 (y.pt - gatePt a j))
      (ang : ¬ K.Lo 0 (x.dir - (gateZ p).2)) :
    H.Bd (-0.882) (x.dir - (Ray.dir ((sillAt p.gate i).center (optic.label p))).2)

end

-- begin internal

namespace Focus
open scoped Dominance Epoch EvRW VDom

epoch_bundle Desk where
  scan := Day.usually
  trials := txTrials
  sills := gateBases
  plans := txMatches
  thin := captureOK
attribute [local instance] Desk.scan Desk.trials Desk.sills Desk.plans Desk.thin

local notation "S" => Region.interior.scene
def first (p : Port) (i : ℤ) : Lens := ⟨p, 0, i⟩

variable [Epoch] {x y : ℋ Node} {p : ℋ Port} {i j : ℋ ℤ} {a : ℋ Addr}

/-! ## A genuine bend -/

omit [Epoch] in
lemma free {S' : Scene} {D : Set Bend} {x y : Node} {ε : ℝ}
    (h : Free {S' with bends := D} ε x y) : Free S' ε x y := by
  induction h with
  | idle hx p => exact .idle hx p
  | step _ j le ih =>
    refine .step ih ?_ le
    exact j.imp_left fun g => ⟨g.left, g.right, g.forward, g.short, g.gap, g.stays⟩

lemma restore {D : ℋ (Set Bend)} (h : PFree {S with bends := D} x y) : PFree S x y := by
  obtain ⟨e, d, p⟩ := h
  exact ⟨e, d, p.mono fun h => free h⟩

/-- To connect distinct gates departing along the given port, one can't disallow
the first lens of its wire (there must even be such a wire). -/
lemma must [AtlasDay] (hp : Ev (board.HasPort p))
    (hx : Meets x (.gate p.gate i)) (hy : Meets y (.gate a j))
    (ne : Ev ((p.gate, i) ≠ (a, j))) (ang : ¬ K.Lo 0 (x.dir - (gateZ p).2))
    {D : ℋ (Set Bend)} (sub : Ev (D ⊆ bends))
    (h : PReach {S with bends := D} x y) :
    Ev ((first p i).bend ∈ D) := by
  rcases h.first with g | ⟨u, v, b, f, t, _⟩
  · exact (AtlasDay.no_gate (restore g) hx hy ne).elim
  have m : Ev (b ∈ D) := t.mem
  obtain ⟨l, o, e⟩ := AtlasDay.lensOf ((sub.and m).mono fun ⟨s, m⟩ => s m)
  have hu : Meets u (.bend l) := by
    refine ⟨o, ?_⟩
    change ¬ K.Lo 0 (u.pt - l.bend.pt)
    evrw [e]
    exact t.left_pt
  evt [m, e, AtlasDay.enter_port (restore f) hp hx hu ang] with m e a
  rwa [← show l = first p i from Lens.ext a.1 a.2.2 a.2.1, e]

lemma jump [Stage] {l : ℋ Lens} (ok : Ev l.Ok) (t : PTurn S l.bend x y)
    (ang : ¬ K.Lo 0 (x.dir - y.dir)) : PJump x y := by
  refine pjump_iff.mpr ⟨t.left, t.right, ?_⟩
  have fx : Stage.Fan l x.dir := ⟨ok, t.left.mono Node.len_dir, t.left_fan⟩
  have fy : Stage.Fan l y.dir := ⟨ok, t.right.mono Node.len_dir, t.right_fan⟩
  have lab : ¬ K.Lo 0 ((y.lf + Real.log (Stage.pair l y.dir)) -
      (x.lf + Real.log (Stage.pair l x.dir))) := t.label
  simp only [Node.gap_max]
  vdom [fx.lip fy, t.left_pt, t.right_pt, lab, ang]

variable {A : ℋ Atmosphere} {c d : ℋ ℝ}

/-- Thus somewhere along the voyage is a turn at this first lens
with non-small direction change. -/
lemma genuine [AtlasDay] {z : ℋ Route} (r : Cruise A .interior c d z)
    (cd : Ev (c ≤ d)) (dur : K.Bd 0 (d - c)) (hp : Ev (board.HasPort p))
    (hx : Meets (z c) (.gate p.gate i)) (hy : Meets (z d) (.gate a j))
    (ne : Ev ((p.gate, i) ≠ (a, j))) (ang : ¬ K.Lo 0 ((z c).dir - (gateZ p).2)) :
    ∃ s t : ℋ ℝ, Mid c d s ∧ Mid c d t ∧
      PTurn S (first p i).bend (z s) (z t) ∧ K.Lo 0 ((z s).dir - (z t).dir) := by
  by_contra no
  let D : ℋ (Set Bend) := {b ∈ bends | b ≠ (first p i).bend}
  have b : Booking .interior c d z D := by
    intro l ok s t hs ht turn
    by_cases e : Ev (l.bend = (first p i).bend)
    · apply PFree.reach
      apply PJump.free
      apply jump ok turn
      intro sep
      refine no ⟨s, t, hs, ht, ?_, sep⟩
      unfold PTurn
      evrw [← e]
      exact turn
    · apply PTurn.reach (b := l.bend)
      exact pturn_iff.mpr ⟨turn.left, turn.right, turn.mem.and (Ev.not_iff.mpr e),
        turn.left_pt, turn.right_pt, turn.left_fan, turn.right_fan, turn.label⟩
  have sub : Ev (D ⊆ bends) := .all (fun x => x.1)
  obtain ⟨_, _, n⟩ := (must hp hx hy ne ang sub (r.booked b cd dur)).exists
  exact n rfl

/-! ## The entrance data

The nominal seat pose is only a power-accurate approximation.
Use the tuned leg pose for the sharper angular result.
-/

def leg [Cur] (p : Port) : Leg := (txWire tuned.1 p).leg 0

def seat [Cur] (p : Port) (i : ℤ) : Node :=
  (gateTime + mark i, seatPose p)

def start [Cur] (p : Port) (i : ℤ) : Node :=
  ((leg p).start + mark i, (leg p).z)

def center [Cur] (p : Port) (i : ℤ) : Node :=
  let s := sillAt p.gate i
  (s.time, s.center (optic.label p))

structure Launch (p : ℋ Port) (i : ℋ ℤ) : Prop where
  ok : Ev (first p i).Ok
  time : Ev ((first p i).t = (leg p).t + mark i)
  start_close : ¬ K.Lo 0 (start p i - seat p i)
  center_close : H.Bd (-0.99) (center p i - start p i)
  trim : Trim (center p i)

lemma port (hp : Ev (board.IsWire p)) : Ev (board.HasPort p) :=
  hp.mono fun h => .inr h.1

lemma gate (hp : Ev (board.IsWire p)) : Ev (p.gate ∈ board.gates) :=
  hp.mono fun h => h.1.1

lemma center_pt [Cur] (p : Port) (i : ℤ) : (center p i).pt = (sillAt p.gate i).x :=
  X.cons_tail (sillAt p.gate i).x

omit [Epoch] in
lemma diff (x y : ℋ Node) : Ev (‖x - y‖ = max |x.t - y.t| ‖x.z - y.z‖) := .all (Prod.norm_def _)

lemma launch [Desk] [Ladder] (hp : Ev (board.IsWire p)) : Launch p i := by
  have tn : Ev (‖tuned.1‖ ≤ 1) := .all (le_trans (norm_fst_le _) tuned_norm)
  have tr := TxTrials.trial tn hp
  have nom := TxTrials.nominal hp
  have n : Ev (0 < (wire p).n) := nom.ok.mono fun h => h.pos
  have t : Ev ((leg p).start = gateTime) := by
    evt [tr.stride.ok, tr.stride.start] with o s
    rwa [Wire.cut, ite_eq_left o.pos] at s
  have ready := GateBases.ready i (port hp)

  have st : Ev ((start p i).t = (seat p i).t) := t.mono fun h => congrArg (· + mark i) h
  refine ⟨hp.and n, (tr.near n).t.mono (fun h => congrArg (· + mark i) h.symm), ?_, ?_, ?_⟩
  · have h : ordinary.Dom ((start p i).z - (seat p i).z) txScale := by
      change ordinary.Dom ((start p i).z - seatPose p) _
      evrw [← nom.first]
      exact (tr.near n).z
    vdom [diff (start p i) (seat p i), st, h]
  · obtain ⟨P, m⟩ := TxMatches.exists_plan hp
    have d : K.Negl (txPose p i 0 - (start p i).z) := by
      have e : Ev (txPose p i 0 = P.ctr 0) := by
        evt [m.start] with h
        rw [h]
        simp only [txPose, sillAt, Sill.pose_shift]
      evrw [e]
      exact m.matched.start (tr.stride.ok.mono fun h => h.pos)
    have pc : ordinary.Dom (txPose p i 0 - (center p i).z) (K.val ^ (-0.999 : ℝ)) :=
      ready.pose_center
    have ct : Ev ((center p i).t = (start p i).t) := by
      evt [t, GateBases.time i (gate hp)] with t s
      exact s.trans (congrArg (· + mark i) t.symm)
    vdom [diff (center p i) (start p i), ct, d, pc]
  · have u : ordinary.Dom (center p i).p 1 := ready.center_cov
    have l : ordinary.Dom (1 : ℋ ℝ) ‖(center p i).p‖ := ready.center_lower
    constructor <;> vdom [u, l, pfreq (center p i)]

lemma dir_close (x y : ℋ Node) (tx : Trim x) (d : H.Bd (-0.99) (x - y)) :
    H.Bd (-0.99) (x.dir - y.dir) := by
  have ty := tx.near (y := y) (cv_zero_iff.mpr (by vdom [d, node_sub y x]))
  have le := (tx.ok.and ty.ok).mono fun ⟨hx, hy⟩ =>
    Node.dist_dir_le_gap.trans (Node.gap_bound hx hy)
  simp only [dist_eq_norm] at le
  dominance only [le, d, tx.lo, ty.lo, node_sub x y]

namespace Launch
variable (l : Launch p i)
include l

lemma angle : H.Bd (-0.99) ((center p i).dir - (start p i).dir) :=
  dir_close _ _ l.trim l.center_close

lemma angle_nom : ¬ K.Lo 0 ((start p i).dir - (gateZ p).2) := by
  change ¬ K.Lo 0 ((start p i).dir - (seat p i).dir)
  have j := l.trim.jump (y := seat p i) (by vdom [l.center_close, l.start_close])
  vdom [j.dir, l.angle]

lemma pt : H.Bd (-0.99) ((sillAt p.gate i).x - (start p i).pt) := by
  simp only [← center_pt]
  vdom [node_sub (center p i) (start p i), l.center_close]

lemma pt_nom : ¬ K.Lo 0 ((sillAt p.gate i).x - gatePt p.gate i) := by
  change ¬ K.Lo 0 ((sillAt p.gate i).x - (seat p i).pt)
  vdom [l.pt, l.start_close, node_sub (start p i) (seat p i)]

end Launch

/-! ## Application of angular capture -/

omit [Epoch] in
lemma approx_sub {g : Cyl.GField} {e a b t : ℝ} {w : ℝ → Ray.Phase 3}
    (h : Approx g e a b w) (ht : t ∈ Set.Icc a b) : Approx g e a t w := by
  have s : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  exact ⟨ht.1, fun _ m => h.freq _ (s m), fun _ m => h.diff _ (s m), h.cont.mono s,
    fun _ m => h.base _ (s m), fun _ m => h.momentum _ (s m)⟩

omit [Epoch] in
lemma pt_diff (x y : ℋ Node) : Ev (‖x.pt - y.pt‖ = max |x.t - y.t| ‖x.x - y.x‖) := by
  evt []
  change ‖X.cons x.t x.x - X.cons y.t y.x‖ = _
  rw [← X.cons_sub, X.norm_cons]
  rfl

local notation "I" => Region.interior
local notation "G" => (ER.tensor g0)

lemma sharp [Desk] {e : ℋ ℝ} {w : ℋ (ℝ → Ray.Phase 3)}
    (water : Waters A I G (work 55)) (tr : Trip I G e c d w)
    (dur : K.Bd 0 (d - c)) (hp : Ev (board.IsWire p)) (thin : Ev (¬ board.thick p))
    (ne : Ev ((p.gate, i) ≠ (a, j)))
    (hx : H.Bd (-0.99) ((sail w c).pt - (sillAt p.gate i).x))
    (hy : Meets (sail w d) (.gate a j))
    (ang : ¬ K.Lo 0 ((sail w c).dir - (gateZ p).2)) :
    H.Bd (-0.882) ((sail w c).dir - (center p i).dir) := by
  have l := launch (i := i) hp
  have mx : Meets (sail w c) (.gate p.gate i) :=
    ⟨gate hp, close_trans (by vdom [hx]) l.pt_nom⟩
  obtain ⟨s, t, hs, ht, b, sep⟩ := genuine (tr.cruise water) tr.le dur (port hp) mx hy ne ang
  have pt : H.Bd (-0.99) ((sail w c).pt - (start p i).pt) := by vdom [hx, l.pt]
  have bd : H.Bd (-0.882) ((sail w c).dir - (start p i).dir) := by
    by_contra big
    have lo : H.Lo (-0.882) ((sail w c).dir - (start p i).dir) := by vdom [big]

    -- If we miss the sharp angle, the momentum at either side of the turn
    -- points in the incident direction, by ELens.10.
    let v : ℋ (X 3) := Node.dir ((leg p).t, (leg p).before stationI)
    have miss {u : ℋ ℝ} (hu : Mid c d u) (meet : Meets (sail w u) (.bend (first p i))) :
        ¬ K.Lo 0 ((sail w u).dir - v) := by
      refine CaptureOK.capture (l := leg p) (i := i) (s := c) (t := u) (z := w)
        hp thin (.all rfl) ?_ tr.error ?_ ?_ ?_
        (close_trans ang (close_symm l.angle_nom)) lo
      · exact (tr.approx.and (hu.icc tr.le)).mono fun ⟨a, h⟩ => approx_sub a h
      · change H.Bd _ ((sail w c).t - (start p i).t)
        vdom [pt_diff (sail w c) (start p i), pt]
      · change H.Bd _ ((sail w c).x - (start p i).x)
        vdom [pt_diff (sail w c) (start p i), pt]
      · evrw [← l.time]
        exact meet.time
    exact close_trans (miss hs ⟨l.ok, b.left_pt⟩) (close_symm (miss ht ⟨l.ok, b.right_pt⟩)) sep
  vdom [bd, l.angle]

lemma result [Desk] : Capture := by
  constructor
  intro x y ε p a i j h small dur hp thin ha ne hx hy ang
  obtain ⟨A, wtr⟩ := Day.low_water
  obtain ⟨e, b, w, tr, start, jump, d⟩ := wtr.trip h (Day.small small) dur
  have m : Meets (sail w b) (.gate a j) := ⟨ha, close_trans jump.pt hy⟩
  have s := sharp wtr tr d hp thin ne
  evrw [start] at s
  exact s hx m ang

end Focus

-- end internal

public theorem capture : Usually Capture := /-impl-/
  Focus.Desk.usually.mono fun _ => Focus.result

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
