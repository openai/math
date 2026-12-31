module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.PacketSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live.Signal
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live.Layout

/-!
# Live packet compiler

## Reachability calculus

A cut describes a digital and analog placement. We join cuts by a timely
plan promising exact transport and the required slotwise locality.

It suffices to concatenate scenes, each a static maneuver (using a port)
during which the hidden remainder of the live packet enters *only as a
translation*. We give the scene interface, expanding the maneuver and
checking analytic locality at every slot.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
open Filter NC Macro

/-- Set of possible emissions already accounted for on the analog side. -/
abbrev Paid (D : Dim) := Finset (Cmd D.d)

structure Cut (D : Dim) (k : Knobs) where
  b : Phase
  paid : Paid D
  layout : Layout D.d k
  reg : Reg k

variable {D : Dim} {A : CB.Alphabet D.d} {k : Knobs}
variable (E : CB.Engine A) (P : Problem D k)

def actionIf (s : Paid D) (x : Input D) : Lift D.d ℂ :=
  if P.cmd .old x ∈ s then Packet.action k x.1.n (P.cmd .old x) else 1

namespace Cut
variable (c : Cut D k) (x : Input D)

def offset : Lift D.d ℂ :=
  position k x.1.n c.layout (P.view c.b x) * actionIf P c.paid x

def seam (lane : Bool) (off : ℕ) : Lift D.d ℂ :=
  CE.seat E k x.1 lane off (P.reg c.reg x) * c.offset P x

end Cut

/-! ### Budget and joining relation -/

structure Bench (E : CB.Engine A) (k : Knobs) : Prop where
  service : Static.Service E k
  pad : k.lo 32950 < k.lo 32500
  cost : k.lo 32500 < k.lo 32400
  rate : k.lo 32800 + (E.K : ℝ) * k.ν ≤ k.lo 31600
  storage : ∀ᶠ n in atTop, Storage k n
  bounds : ∀ᶠ n in atTop, Bounds D.d k n

theorem eventually_bench (h : ∀ᶠ k in hierarchy, Static.Service E k) :
    ∀ᶠ k in hierarchy, Bench E k := by
  have rate : ∀ᶠ k in hierarchy, k.lo 32950 < k.lo 32500 ∧ k.lo 32500 < k.lo 32400 ∧
      k.lo 32800 + (E.K : ℝ) * k.ν ≤ k.lo 31600 := by knobs
  filter_upwards [h, rate, eventually_gap, Knobs.eventually_strong] with k s h g _
  exact ⟨s, h.1, h.2.1, h.2.2, eventually_storage k g, eventually_bounds ..⟩

def allowance := budget D.d (max (E.C + 1) 2)

theorem allowance_pos : 0 < allowance E := by
  unfold allowance budget
  positivity

def cost (k : Knobs) (n m : ℕ) := m * 2 ^ ⌈k.lo 32500 * n⌉₊

theorem runs_cost (k : Knobs) (m : ℕ) :
    Runs .nc (Job.ctx D) (fun j => cost k j.n m) := by
  change Runs .nc (Job.ctx D) (fun j => cost k ((Job.ctx D).n j) m)
  unfold cost
  nc

theorem affordable (B : Bench E k) (m : ℕ) :
    ∀ᶠ n in atTop, cost k n m ≤ k.stripLen n := by
  have h : RateBound atTop id (0 + k.lo 32500) (fun n => (cost k n m).size) :=
    (RateBound.const m.size).size_mul ((RateBound.ceil_mul (by positivity)).size_two_pow)
  rw [zero_add] at h
  exact (h.eventually_lt_mul tendsto_id B.cost).mono fun _ hn =>
    (Nat.size_le.mp (Nat.cast_le.mp (hn.le.trans (Nat.le_ceil _)))).le

/-- Correct path at fixed parameters. -/
structure Track (lane : Bool) (p : Priv D) (off len : ℕ) (c d : Cut D k)
    (u : Mask.State → StrictPath E) : Prop where
  length x : (u x).len = len * E.time (k.width p.n)
  on x : (P.M p).Valid x →
    (u x).On (Metric.closedBall 0 (Packet.reach k p.n)) (len * E.time (k.width p.n))
      (c.seam E P (p, x) lane off) (d.seam E P (p, x) lane (off + len))
  locality ptr j : j < len * E.time (k.width p.n) →
    Packet.Locality k p.n (P.M p) (allowance E) u ptr j

/-- We can join two cuts within a fixed number of scene allowances. -/
def Join (c d : Cut D k) : Prop :=
  ∃ m : ℕ, ∀ (lane : Bool) (off len : Job D → ℕ),
    Runs .nc (Job.ctx D) off → Runs .nc (Job.ctx D) len →
    (∀ᶠ j in (Job.ctx D).l, cost k j.n m ≤ len j) →
    ∃ (ops : Job D → List (CB.Op A)) (u : Input D → StrictPath E),
      Index .nc (Job.ctx D) ops ∧
      (∀ j, (ops j).length = len j) ∧
      RunsPath (.rate (k.lo 31600)) P.full u ∧
      ∀ᶠ p in P.base.l,
        Deck E (p.job.boot k) lane (off p.job) (ops p.job) →
          Track E P lane p (off p.job) (len p.job) c d (fun x => u (p, x))

variable {E P}
variable {lane : Bool} {p : Priv D} {c d e : Cut D k}
variable {u v : Mask.State → StrictPath E}

theorem inherit_slot {n ptr i j} {M : Packet.Machine D k} {C}
    (h : Packet.Locality k n M C u ptr i)
    (eq : ∀ x, (v x).tag j = (u x).tag i ∧ (v x).loc j = (u x).loc i) :
    Packet.Locality k n M C v ptr j := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, fun x ex hx => ?_⟩
  obtain ⟨g, hg, h⟩ := h x ex hx
  refine ⟨g, hg, fun s hs => ?_⟩
  dsimp only
  rewrite [(eq _).1, (eq _).1, (eq _).2]
  exact h s hs

theorem Track.append {off m n}
    (hu : Track E P lane p off m c d u)
    (hv : Track E P lane p (off + m) n d e v) :
    Track E P lane p off (m + n) c e (fun x => (u x).append (v x)) where
  length x := by rw [StrictPath.len_append, hu.length, hv.length, Nat.add_mul]
  on x hx := by
    rewrite [← Nat.add_assoc, Nat.add_mul]
    exact (hu.on x hx).append (hv.on x hx)
  locality ptr j hj := by
    rw [Nat.add_mul] at hj
    by_cases h : j < m * E.time (k.width p.n)
    · exact inherit_slot (hu.locality ptr _ h) fun x => by simp [StrictPath.append, hu.length, h]
    · refine inherit_slot
        (hv.locality ptr (j - m * E.time (k.width p.n)) (by omega)) ?_
      intro x
      simp [StrictPath.append, hu.length, h]

theorem Join.trans (h : Join E P c d) (h' : Join E P d e) :
    Join E P c e := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  refine ⟨m + n, fun lane off len ro rl hl => ?_⟩
  let a := fun j => min (cost k (Job.n j) m) (len j)
  have ra : Runs .nc (Job.ctx D) a := (runs_cost ..).minNat rl
  have total (j) : a j + (len j - a j) = len j :=
    Nat.add_sub_of_le (min_le_right ..)
  have bound (j) (hj : cost k (Job.n j) (m + n) ≤ len j) :
      cost k j.n m ≤ a j ∧ cost k j.n n ≤ len j - a j := by
    unfold a cost
    rw [cost, Nat.add_mul] at hj
    omega
  obtain ⟨_, _, i, l, r, g⟩ := h lane off a ro ra (hl.mono fun j hj => (bound j hj).1)
  obtain ⟨_, _, i', l', r', g'⟩ := h' lane _ _ (ro.add ra) (rl.sub ra)
    (hl.mono fun j hj => (bound j hj).2)
  refine ⟨_, _, i.append i', fun j => by rw [List.length_append, l, l', total],
    r.append r', (g.and g').mono fun p hp deck => ?_⟩
  have hd := deck.right
  rewrite [l] at hd
  rewrite [← total p.job]
  exact (hp.1 deck.left).append (hp.2 hd)

/-! ### One scene in a static port frame -/

namespace Scene
open Lift
variable (P c) (port : Port D.d k) (x : Input D)

def origin : Lift D.d ℂ :=
  port.placement x.1 (P.view c.b x)

def across : Lift D.d ℂ :=
  (origin P c port x)⁻¹ * CE.staticPlace k x.1

def enter : Lift D.d ℂ :=
  across P c port x * c.offset P x

theorem start :
    origin P c port x * enter P c port x = CE.staticPlace k x.1 * c.offset P x := by
  rw [enter, across, ← mul_assoc, mul_inv_cancel_left]

theorem across_sealed : across P c .sealed x = 1 := inv_mul_cancel _

theorem enter_sealed : enter P c .sealed x = c.offset P x := by
  rw [enter, across_sealed, one_mul]

theorem runs_enter :
    RunsLift .nc P.full (enter P c port) := by
  have rc := P.runs_cmd .old
  have n := P.sight.runs_n
  have pn := P.sight.poly_n
  have ra : RunsLift .nc P.full (actionIf P c.paid) :=
    RunsLift.ite (rc.finite (· ∈ c.paid)) (runs_action k n pn rc) .one
  have h : RunsLift .nc P.full (fun x => CE.staticPlace k x.1) := by
    unfold CE.staticPlace
    have p := P.self.fst
    nc
  exact (((port.runs_placement P.self.fst pn (P.runs_view c.b)).inv).mul
    h).mul
      ((runs_position k c.layout n pn (P.runs_view c.b)).mul ra)

/-- Transport conditions for one primitive scene in its port frame. -/
structure Pass (P : Problem D k) (c d : Cut D k) (port : Port D.d k)
    (x : Input D) (dom : Set (Pairs D.d ℂ)) (last : Lift D.d ℂ) : Prop where
  zero : 0 ∈ dom
  moves {t} : port.scope ⊆ t → ∀ {r}, ‖r‖ ≤ 2 → ∀ {z}, ‖z‖ ≤ tip k x.1.n →
    (across P c port x).f
      ((translate (motion k x.1.n c.layout (P.view c.b x) t r)).f z) ∈ dom
  stop : last * enter P c port x = CE.staticPlace k x.1 * d.offset P x

theorem good_if : (actionIf P c.paid x).Good := by
  unfold actionIf
  split
  · exact good_action ..
  · exact .one

theorem small_if (hb : Bounds D.d k x.1.n)
    {z} (hz : ‖z‖ ≤ buffer k x.1.n) :
    ‖(actionIf P c.paid x).f z‖ ≤ tip k x.1.n := by
  unfold actionIf
  split
  · exact hb.size _ _ hz
  · exact hz.trans hb.depth

variable {P c port x} {dom : Set (Pairs D.d ℂ)} {last : Lift D.d ℂ}

theorem Pass.maps (h : Pass P c d port x dom last) (hb : Bounds D.d k x.1.n) :
    Set.MapsTo (enter P c port x).f (Metric.closedBall 0 (Packet.reach k x.1.n)) dom := by
  rintro z hz
  have hz' : ‖z‖ ≤ buffer k x.1.n :=
    (mem_closedBall_zero_iff.mp hz).trans ((le_add_of_nonneg_right (reach_pos ..).le).trans_eq
      (two_mul _).symm)
  have m := h.moves (by rfl) (r := 0) (by norm_num) (small_if P c x hb hz')
  rw [motion_zero] at m
  exact m

def node (P : Problem D k) (c : Cut D k) (x : Input D) (pose : Lift D.d ℂ) : State D.d :=
  ⟨P.reg c.reg x, pose⟩

theorem at_seam (E : CB.Engine A) (lane off)
    {a g : Lift D.d ℂ} (h : a * g = CE.staticPlace k x.1 * c.offset P x) :
    seam E (x.1.job.boot k) lane off (node P c x a) * g =
      c.seam E P x lane off := by
  unfold seam Cut.seam CE.seat
  dsimp only [node]
  rewrite [mul_assoc, h, ← mul_assoc]
  rfl

/-- At a fixed invocation, path in the port frame. -/
structure Raw (P : Problem D k) (c d : Cut D k) (port : Port D.d k)
    (x : Input D) (dom : Set (Pairs D.d ℂ)) (last : Lift D.d ℂ)
    (lane : Bool) (off len : ℕ) (q : StrictPath E) : Prop where
  pass : Pass P c d port x dom last
  bounds : Bounds D.d k x.1.n
  storage : Storage k x.1.n
  seats : CK.SeatBounds E k x.1.n
  on : q.On dom (len * E.time (k.width x.1.n))
    (seam E (x.1.job.boot k) lane off (node P c x (origin P c port x)))
    (seam E (x.1.job.boot k) lane (off + len) (node P d x last))

def guard (P : Problem D k) (c : Cut D k) (port : Port D.d k)
    (p : Priv D) (ptr : ℕ) : Finset (Seg k) :=
  P.spine p ptr ∪ c.reg.scope ∪ port.scope

theorem guard_card (c : Cut D k) (port : Port D.d k)
    (hp : P.Ready p) (ptr) :
    (guard P c port p ptr).card ≤ 6 * k.K := by
  have h : port.scope.card ≤ k.K := by
    cases port
    · exact Nat.zero_le _
    · exact protects_card ..
  exact (Finset.card_union_le ..).trans
    ((Nat.add_le_add ((Finset.card_union_le ..).trans
      (Nat.add_le_add (hp.card ptr) c.reg.card)) h).trans (by omega))

theorem stable (hx : P.Valid x) {s}
    (hs : Disjoint (guard P c port x.1 x.2.1) s) :
    let y := erase s x
    node P c y (origin P c port y) = node P c x (origin P c port x) ∧
    across P c port y = across P c port x ∧
    c.offset P y =
      translate (motion k x.1.n c.layout (P.view c.b x)
        (guard P c port x.1 x.2.1) (mask k x.1.n s)) * actionIf P c.paid x := by
  dsimp only
  have ⟨h, hp⟩ := Finset.disjoint_union_left.mp hs
  have ⟨hh, hr⟩ := Finset.disjoint_union_left.mp h
  have f : P.Free x s := ⟨hx, hh⟩
  have eq : origin P c port (erase s x) = origin P c port x := by
    unfold origin
    rewrite [f.view]
    exact port.placement_stable _ _ hp
  refine ⟨by rw [eq, node, node, f.reg hr], ?_, ?_⟩
  · rw [across, across, eq]; rfl
  · rw [motion_mask _ _ _ _ hs, Cut.offset, f.view, actionIf, actionIf, f.cmd]; rfl

namespace Raw
variable {off len : ℕ} {q : StrictPath E}
variable (h : Raw P c d port x dom last lane off len q)
include h

theorem right :
    (q.right (enter P c port x)).On (Metric.closedBall 0 (Packet.reach k x.1.n))
      (len * E.time (k.width x.1.n))
      (c.seam E P x lane off) (d.seam E P x lane (off + len)) := by
  rewrite [← at_seam E lane off (start P c port x), ← at_seam E lane _ h.pass.stop]
  exact h.on.right _ (h.pass.maps h.bounds)

theorem good (he : E.Spec) {j} (hj : j ≤ q.len) :
    (q.loc j * across P c port x).Good := by
  induction j with
  | zero =>
    change (q.start * _).Good
    rewrite [h.on.start, seam, mul_assoc, across]
    dsimp only [node]
    rewrite [mul_inv_cancel_left]
    exact (h.seats.seat x.1 rfl lane off _).good
  | succ j ih =>
    rewrite [h.on.step j hj, mul_assoc]
    exact (he.score.slots _).kick.good.mul (ih (Nat.le_of_succ_le hj))

-- Keep this path q fixed and vary its input frame analytically with
-- the hidden data. At deletion toggles the frame change is precisely
-- entry with the corresponding erased state.
theorem slot (he : E.Spec) (hx : P.Valid x) {j} (hj : j ≤ q.len) :
    ∃ g : (Seg k → ℝ) × Pairs D.d ℝ → Pairs D.d ℝ × ℝ,
      ABound 1 (fun y => g y - g 0) 0 (allowance E) ∧
      ∀ s, Disjoint (guard P c port x.1 x.2.1) s →
        let a := ((q.right (enter P c port (erase s x))).loc j).realPart
        ∀ z : Pairs D.d ℝ,
          (a.f (Packet.reach k x.1.n • z), a.cot (Packet.reach k x.1.n • z)) =
            g (Mask.mute (δ k x.1.n ^ 2) s, z) := by
  let t := guard P c port x.1 x.2.1
  have sub : port.scope ⊆ t := Finset.subset_union_right
  obtain ⟨g, hg, read⟩ := continuation (h.good he hj) (good_if P c x)
    (diff_motion x.1.n c.layout (P.view c.b x) t) (le_max_right (E.C + 1) _)
    (fun _ hz => (small_if P c x h.bounds hz).trans h.bounds.le_one)
    (fun _ hr => (h.storage.motion_le _ _ _ hr).trans (grain_le_one ..))
    (fun _ hr _ hz =>
      (h.on.bound j hj _ (h.pass.moves sub hr (small_if P c x h.bounds hz))).trans
        (le_max_left ..))
  refine ⟨g, hg, fun s hs => ?_⟩
  have st := stable hx hs
  have e : (q.right (enter P c port (erase s x))).loc j =
      q.loc j * across P c port x * c.offset P (erase s x) := by
    dsimp only [StrictPath.right, enter]
    rw [st.2.1, mul_assoc]
  have good : (c.offset P (erase s x)).Good :=
    (good_position ..).mul (good_if _ _ _)
  dsimp only
  rewrite [e]
  exact read s _ ((h.good he hj).mul good).real (congrArg (_ * ·) st.2.2)

end Raw

/-- Path obtained by expanding in the port frame. -/
def raw (E : CB.Engine A) (P : Problem D k) (c : Cut D k) (port : Port D.d k)
    (lane : Bool) (off : ℕ) (plan : Plan D.d) (x : Input D) : StrictPath E :=
  path E (x.1.job.boot k) lane off plan (node P c x (origin P c port x))

theorem tag (q : StrictPath E) (x y) (j) : (q.right x).tag j = (q.right y).tag j := rfl

-- Because the path in the port frame was generated from the exposed
-- data alone, it is exactly the same upon erasure.
theorem track (he : E.Spec) (hp : P.Ready p) (off : ℕ) (plan : Plan D.d)
    (h : ∀ y, (P.M p).Valid y → ∃ dom last,
      Raw P c d port (p, y) dom last lane off plan.length
        (raw E P c port lane off plan (p, y))) :
    Track E P lane p off plan.length c d
      (fun y => (raw E P c port lane off plan (p, y)).right (enter P c port (p, y))) where
  length _ := rfl
  on _ v := by obtain ⟨_, _, h⟩ := h _ v; exact h.right
  locality ptr j hj := by
    refine ⟨_, guard_card c port hp ptr, fun y eq hy => ?_⟩
    subst ptr
    have valid : P.Valid (p, y) := ⟨hp, hy⟩
    obtain ⟨_, _, h⟩ := h y hy
    obtain ⟨g, hg, read⟩ := h.slot he valid (j := j) hj.le
    refine ⟨g, hg, fun s hs => ?_⟩
    have eq : raw E P c port lane off plan (erase s (p, y)) =
        raw E P c port lane off plan (p, y) := by
      unfold raw
      rewrite [(stable valid hs).1]
      rfl
    change raw E P c port lane off plan (p, deletion k p.n s y) = _ at eq
    dsimp only
    rewrite [eq]
    refine ⟨tag .., ?_⟩
    simpa only [erase] using read s hs

/-- Book one primitive scene, including padding for the requested length. -/
theorem join (B : Bench E k) (c d : Cut D k) (port : Port D.d k)
    {dom : Input D → Set (Pairs D.d ℂ)} {last : Input D → Lift D.d ℂ}
    (move : P.W.Can E k dom (fun x => node P c x (origin P c port x))
      (fun x => node P d x (last x)))
    (pass : ∀ᶠ x in P.full.l, Pass P c d port x (dom x) (last x)) :
    Join E P c d := by
  refine ⟨1, fun lane off len ro rl hl => ?_⟩
  obtain ⟨plan, i, l, w⟩ := move.pad B.pad rl (hl.mono fun j hj =>
    (Nat.sub_le ..).trans (by rw [cost, one_mul] at hj; exact hj))
  have run := runs_path B.service.spec (k.lo_pos 32800).le (k.lo_pos 32000).le
    (Job.runs_boot k ((Job.runs_self D).lift P.W.ext)) k.rate_width (.const lane)
    (ro.lift P.W.ext).up (i.lift P.W.ext).up w (pass.mono fun _ h => h.zero)
  refine ⟨_, _, index_block i, fun j => (length_block _).trans (l j),
    (run.mono (m' := .rate (k.lo 31600)) B.rate).right (runs_enter P c port).up, ?_⟩

  obtain ⟨_, cert⟩ := w
  have t := Priv.tendsto P.S k
  filter_upwards [P.ready, Mask.eventually_calls.mp (pass.and cert.valid),
    t.eventually B.bounds, t.eventually B.storage, t.eventually B.service.seats]
    with p hp h hb hs hseat deck
  rewrite [← l]
  refine track (port := port) B.service.spec hp _ _ ?_
  intro y hy
  obtain ⟨pass, valid⟩ := h y hy
  exact ⟨_, _, pass, hb, hs, hseat, path_on B.service.spec.toValid pass.zero deck valid⟩

end Scene

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live

/-!
## Choreography

This is the choreography. Here is one post-reset block, between the
two packed cuts. In addition to manipulating header bits, we can

* sweep chunks from one rail onto another, reading them;
* at the same time, capture just the bits for one digital pulse;
* issue the analog action with the packet on a free rail;
* step the digital program by a translation of the packet,
  then update the captured signal in place.

All the information-gathering is reversible. We thus do both the
analog and digital actions, clean up, and compute a flag for the new
digital state. There is also the pre-reset block which just cleans
a flag. Every move below uses the joining relation above,
automatically ensuring prefix locality throughout.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
open NC Filter

variable {D : Dim} {k : Knobs} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {P : Problem D k}

structure Both (E : CB.Engine A) (P : Problem D k) (c d : Cut D k) : Prop where
  fwd : Join E P c d
  bwd : Join E P d c

theorem Both.rev {c d} (h : Both E P c d) : Both E P d c := ⟨h.bwd, h.fwd⟩

theorem Both.trans {c d e} (h : Both E P c d) (h' : Both E P d e) :
    Both E P c e :=
  ⟨h.fwd.trans h'.fwd, h'.bwd.trans h.bwd⟩

/-! ### Basic scenes: edit and shear -/

theorem see {α : Type} {C : Ctx α} {x : α → Input D} (v : P.W.View C x)
    (h : Runs .nc C (fun i => Static.standard k (x i).1)) : P.Sight C x :=
  ⟨Static.recover (P.sight.ext.tendsto.comp v.tendsto) v.ext h, v.tendsto⟩

variable (B : Bench E k) (P) (b : Phase) (paid : Paid D)
include B

def Swap (P : Problem D k) (b : Phase) (port : Port D.d k) (r r' : Reg k) : Prop :=
  ∀ {α : Type} {C : Ctx α} {x}, P.Sight C x →
    Runs .nc C (fun i => port.read (x i).1.n (P.view b (x i))) →
      (Runs .nc C (fun i => P.reg r (x i)) ↔ Runs .nc C (fun i => P.reg r' (x i)))

theorem edit_one (port : Port D.d k) {L} (hp : port.fits L)
    {r r'} (h : Swap P b port r r') :
    Join E P ⟨b, paid, L, r⟩ ⟨b, paid, L, r'⟩ := by
  have iff {α : Type} {C : Ctx α} {x} (v : P.W.View C x)
      (hw : Runs .nc C (fun i => port.data (x i).1 (P.view b (x i)))) :=
    let pair := port.recover (p := fun i => (x i).1) v.large.runs
      (v.large.eventually B.storage) hw
    h (see v pair.1) pair.2
  have st := P.W.large.eventually B.storage
  have m := B.service.edit (W := P.W) (port.runs_lengths .n)
    (port.runs_data P.self.fst P.sight.poly_n (P.runs_view b))
    (st.mono fun x s => port.valid x.1 _ s)
    (P.register r) (P.register r')
    (fun v hx hw => (iff v hw).mp hx)
    (fun v hx hw => (iff v hw).mpr hx)
  refine Scene.join B _ _ port (last := fun x => port.placement x.1 (P.view b x)) m ?_
  filter_upwards [st, P.W.large.eventually B.bounds, P.W.large.eventually B.service.seats]
    with x s u w
  refine ⟨?_, fun sub _ hr _ hz =>
    port.enter x.1 _ s (u.load.trans w.room) hp sub hr hz, ?_⟩
  · intro a
    rw [Pi.zero_apply, norm_zero]
    exact (CD.room_pos ..).le
  · exact Scene.start P ⟨b, paid, L, r⟩ port x

theorem edit (port : Port D.d k) {L} (hp : port.fits L)
    {r r'} (h : Swap P b port r r') :
    Both E P ⟨b, paid, L, r⟩ ⟨b, paid, L, r'⟩ :=
  ⟨edit_one P B b paid port hp h,
    edit_one P B b paid port hp (fun v hw => (h v hw).symm)⟩

def Audible (P : Problem D k) (r : Reg k) (t : Input D → ℝ) : Prop :=
  ∀ {α : Type} {C : Ctx α} {x}, P.Sight C x →
    Runs .nc C (fun i => P.reg r (x i)) → RunsQ .nc C (fun i => t (x i))

theorem issue (s : Shape D.d) (t : Input D → ℝ) {c d : Cut D k} (eq : d.reg = c.reg)
    (hear : Audible P c.reg t)
    (act : ∀ x : Input D, Storage k x.1.n → Bounds D.d k x.1.n →
      Request k x.1.n s (t x) ∧
      s.lift (t x : ℂ) * c.offset P x = d.offset P x) :
    Join E P c d := by
  have st := P.W.large.eventually (B.storage.and B.bounds)
  have m := B.service.issue (W := P.W) (t := t) (N := 10) (P.register c.reg).runs
    (Static.runs_standard k P.self.fst P.sight.poly_n) (.const s)
    ((st.and (P.register c.reg).size).mono fun x h =>
      ⟨h.2, Static.fits k x.1, (act x h.1.1 h.1.2).1.demand⟩)
    (fun v hr hw => (hear (see v hw) hr).up)
  refine Scene.join B c d .sealed
    (dom := fun x => domain k x.1.n s (t x))
    (last := fun x => CE.staticPlace k x.1 * s.lift (t x : ℂ)) ?_ ?_
  · unfold Scene.node
    rewrite [eq]
    exact m
  filter_upwards [st] with x hx
  obtain ⟨req, e⟩ := act x hx.1 hx.2
  constructor
  · apply req.room
    rw [norm_zero]
    exact (load_pos ..).le
  · intro _ _ _ hr _ hz
    rewrite [Scene.across_sealed]
    exact req.room _ (hx.1.load _ _ _ hr hz)
  · rw [Scene.enter_sealed, mul_assoc, e]

theorem nudge (r : Reg k) (a : Axis D.d) (t : Input D → ℝ) {b b' : Phase} {L L'}
    (chg : ∀ x : Input D,
      Change k x.1.n a L L' (P.view b x) (P.view b' x) (t x))
    (hear : Audible P r t) :
    Join E P ⟨b, paid, L, r⟩ ⟨b', paid, L', r⟩ := by
  refine issue P B (.lin a.swap) (fun x => time a (t x)) rfl
    (fun v hr => runs_time a (hear v hr)) ?_
  intro x st hb
  refine ⟨(chg x).request st hb, ?_⟩
  simp only [Cut.offset]
  rw [← mul_assoc, (chg x).act]

/-! ### Reversible sweeps

Transfer one chunk, staging it in the register while in transit.
This allows the snapshot to be updated during the sweep, provided
that having the current chunk suffices to intercompute.
-/

/-- Cut with no chunk in transit. -/
abbrev cut (b : Phase) (paid : Paid D) (L : Layout D.d k) (s : Snap) : Cut D k :=
  ⟨b, paid, L, ⟨s, none⟩⟩

abbrev homeCut (k : Knobs) (b : Phase) (paid : Paid D) (s : Snap) :=
  cut b paid (dock D.d k) s

def Step (s s' : Snap) (i : Idx k) : Prop :=
  ∀ {α : Type} {C : Ctx α} {x}, P.Sight C x →
    Runs .nc C (fun a => P.piece b i (x a)) →
    (P.Known C x s ↔ P.Known C x s')

theorem revise (L : Layout D.d k) {s s' : Snap}
    (h : ∀ {α : Type} {C : Ctx α} {x}, P.Sight C x →
      (P.Known C x s ↔ P.Known C x s')) :
    Both E P (cut b paid L s) (cut b paid L s') :=
  edit P B b paid .sealed trivial fun v _ =>
    (P.no_stage _).trans ((h v).trans (P.no_stage _).symm)

theorem pick {a i j L U} (h : Push a i j L U)
    {s s' : Snap} (step : Step P b s s' i) :
    Both E P (cut b paid U s) ⟨b, paid, L, ⟨s', some (b, i)⟩⟩ := by
  let r : Reg k := ⟨s', some (b, i)⟩
  have e : Both E P (cut b paid U s) ⟨b, paid, U, r⟩ :=
    edit P B b paid (.inspect a i j) h.top fun v hc =>
      (P.no_stage _).trans ((step v hc).trans (P.loaded _ hc).symm)
  let t := fun x : Input D => move k x.1.n j (P.piece b i x)
  have hear : Audible P r t :=
    fun v hr => runs_move k j v.runs_n v.poly_n ((P.known_iff r).mp hr).2
  exact e.trans
    ⟨nudge P B paid r a (fun x => -t x) (fun _ => (h.change ..).rev) (fun v hr => (hear v hr).neg),
      nudge P B paid r a t (fun _ => h.change ..) hear⟩

theorem transfer (sh : Shuttle D.d) (i : Idx k)
    {s s' : Snap} (step : Step P b s s' i) :
    Both E P (cut b paid (sh.sweep k i.val) s)
      (cut b paid (sh.sweep k (i.val + 1)) s') :=
  (pick P B b paid (sh.push_home i) step).trans
    (pick P B b paid (sh.push_other i) (fun _ _ => .rfl)).rev

theorem sweep (sh : Shuttle D.d) (s : ℕ → Snap)
    (step : ∀ i : Idx k, Step P b (s i.val) (s (i.val + 1)) i) :
    Both E P (homeCut k b paid (s 0))
      (cut b paid (sh.endAt k) (s (count k))) := by
  suffices ∀ n, n ≤ count k →
      Both E P (homeCut k b paid (s 0)) (cut b paid (sh.sweep k n) (s n)) from
    this _ le_rfl
  intro n hn
  induction n with
  | zero =>
    rewrite [sh.zero]
    exact revise P B b paid _ (fun _ => .rfl)
  | succ n ih =>
    exact (ih (Nat.le_of_succ_le hn)).trans
      (transfer P B b paid sh ⟨n, hn⟩ (step ⟨n, hn⟩))

theorem shiftAll (sh : Shuttle D.d) (s : Snap) :
    Both E P (homeCut k b paid s) (cut b paid (sh.endAt k) s) :=
  sweep P B b paid sh (fun _ => s) (fun _ => fun _ _ => .rfl)

/-- Capture in one sweep and return with unchanged snapshot. -/
theorem capture (a : Phase) (f : Flag) :
    Both E P (homeCut k b paid ⟨f, .off⟩)
      (homeCut k b paid ⟨f, .whole k b a⟩) := by
  obtain ⟨sh, _⟩ := clearing D.two_le (.lin (.inl 0))
  have h := sweep P B b paid sh (fun j => ⟨f, .progress b a j⟩)
    (fun i => fun v hc => v.progress b a f i hc)
  exact h.trans (shiftAll P B b paid sh _).rev

theorem hatch :
    Both E P (homeCut k b paid ⟨.zero, .off⟩)
      (homeCut k b paid ⟨.hatch b, .off⟩) :=
  ((capture P B b paid b .zero).trans
    (revise P B b paid _ (fun v => v.hatch b))).trans
      (capture P B b paid b (.hatch b)).rev

/-! ### Issuing and stepping -/

abbrev focus (k : Knobs) (b : Phase) : Snap := ⟨.zero, .whole k b .old⟩

/-- Handle one more possible emission. Sweep the packet out of
the way of this shear, issue (possibly zero), sweep back. -/
theorem emit (a : Cmd D.d) (ha : a ∉ paid) :
    Join E P (homeCut k .old paid (focus k .old))
      (homeCut k .old (insert a paid) (focus k .old)) := by
  obtain ⟨sh, free⟩ := clearing D.two_le a.shape
  refine (shiftAll P B .old paid sh _).fwd.trans (Join.trans ?_
    (shiftAll P B .old (insert a paid) sh _).bwd)
  refine issue P B a.shape
    (fun x => if P.cmd .old x = a then force k x.1.n a else 0) rfl ?_ ?_
  · exact fun v hr => RunsQ.ite ((v.cmd ((P.no_stage _).mp hr)).eq (.const _))
      (runs_force k v.runs_n v.poly_n (.const _)) .zero
  · intro x _ hb
    dsimp only [cut, Cut.offset]
    rewrite [(free ..).left_comm]
    refine And.imp_right (congrArg (_ * ·)) ?_
    simp only [actionIf, Finset.mem_insert]
    by_cases e : P.cmd .old x = a
    · rw [ite_eq_left e, ite_eq_left (Or.inl e), e, ite_eq_right ha, mul_one, action]
      exact ⟨hb.action a, rfl⟩
    · rw [ite_eq_right e, Complex.ofReal_zero, Shape.lift_zero, one_mul]
      exact ⟨hb.zero _, by simp only [or_iff_right e]⟩

/-- Capture and issue a set of possible emissions. -/
theorem analog :
    Join E P (homeCut k .old ∅ ⟨.zero, .off⟩)
      (homeCut k .old paid (focus k .old)) := by
  induction paid using Finset.induction_on with
  | empty => exact (capture P B .old ∅ .old .zero).fwd
  | insert _ _ ha ih => exact ih.trans (emit P B _ _ ha)

/-- Step by translating the packet to the next value and
then advancing the snapshot (keeping the address selection). -/
theorem advance :
    Join E P (homeCut k .old paid (focus k .old))
      (homeCut k .new paid (focus k .new)) := by
  have gate := revise P B .new paid (dock D.d k) (fun v => v.gate .zero)
  exact (nudge P B paid ⟨focus k .old, none⟩ (home D.d) _
    (fun _ => change_dock ..)
    (fun v hr => v.change ((P.no_stage _).mp hr) (full k))).trans gate.fwd

/-! ### The two blocks -/

def src (D : Dim) (k : Knobs) (post : Bool) : Cut D k :=
  homeCut k .old ∅ ⟨bif post then .zero else .hatch .old, .off⟩

def dst (D : Dim) (k : Knobs) (post : Bool) : Cut D k :=
  bif post then homeCut k .new Finset.univ ⟨.hatch .new, .off⟩
  else homeCut k .old ∅ ⟨.zero, .off⟩

theorem run (post : Bool) :
    Join E P (src D k post) (dst D k post) := by
  cases post
  · exact (hatch P B .old ∅).bwd
  · exact (((analog P B _).trans (advance P B _)).trans
      (capture P B .new _ .old .zero).bwd).trans (hatch P B .new _).fwd

omit B

theorem seat (E : CB.Engine A) (f : Flag) (x : Input D) (lane : Bool) (off : ℕ) :
    (homeCut k b paid ⟨f, .off⟩).seam E P x lane off =
      (packet k).place E k x.1 lane off (P.flag f x).toNat (P.view b x) *
        actionIf P paid x := by
  simp only [Cut.seam, Cut.offset, position_dock, Problem.reg_flag, Packet.place,
    mul_assoc]

theorem cmd_eq (x : Input D) :
    P.cmd b x = (P.M x.1).emit (P.view b x) := rfl

theorem flag_eq (x : Input D) :
    (P.flag (.hatch b) x).toNat = Packet.flag (P.M x.1) (P.view b x) :=
  congrArg (fun (c : Cmd D.d) => c.isHatch.toNat) (cmd_eq P b x)

variable {P}

theorem readout {lane post p off len u}
    (h : Track E P lane p off len (src D k post) (dst D k post) u)
    {x} (hx : (P.M p).Valid x) :
    (packet k).ExactPath E k p lane post off len (P.M p) x (u x) := by
  have path := h.on x hx
  cases post <;>
    simp only [src, dst, Bool.cond_false, Bool.cond_true, seat, actionIf, Finset.notMem_empty,
      Finset.mem_univ, ↓reduceIte, mul_one, flag_eq, cmd_eq] at path <;>
    exact path

theorem compiles (B : Bench E k)
    (many : wires D ≤ k.K) (small : slope k < k.ν / 1000) :
    (packet k).Compiles E k := by
  intro S lane post off len c ro rl hl out
  let P : Problem D k := ⟨S, c, out, many, small⟩
  obtain ⟨m, h⟩ := run P B post
  obtain ⟨_, u, i, l, r, t⟩ := h lane off len ro rl
    ((((Job.tendsto D).eventually (affordable E B m)).and hl).mono fun _ h => h.1.trans h.2)
  refine ⟨_, fun p x => u (p, x), _, i, Eventually.of_forall l,
    fun e _ rx v => r.lift (P.ext e rx v), allowance_pos E, t.mono fun p hp deck => ?_⟩
  exact ⟨fun _ hx => readout (hp deck) hx, (hp deck).locality⟩

public theorem theorem_of (mint : Minting) (st : CD.StaticSpec) :
    PacketTheorem := by
  intro D A E band spec
  filter_upwards [eventually_bench E (Static.eventually_service mint st band spec),
    (tendsto_knob_ord 38000).eventually (eventually_ge_atTop (wires D)),
    rate_span_small, eventually_gap]
    with k B many small gap
  exact ⟨packet k, good gap, compiles B many small⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
