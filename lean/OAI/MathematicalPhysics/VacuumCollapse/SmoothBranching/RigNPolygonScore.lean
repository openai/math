module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign

/-!
# Score of a scaffold

Nb1.2: graph and coarse schedule. We serialize link/gate events into slots.
Every cord has a path of the same length (ticks per slot). This simplifies
Gap T: paths compared against link paths are even separated in time.
At a gate all the incoming paths use the same slot, attached by sockets to
distinct bridges; the outgoing path, if any, uses the following slot.

All labels in this file are **lifted**, not on the quotient. Each `Row` is a
cycle running indefinitely (`cy`), or a path at a particular echo (`path`,
including terminal leg if any). Thus a lifted passage along a row simply
uses an integer interval there. The absolute tick increments by one even
when switching rows.

We use one type `Tick` for labels, storing the row and absolute tick.
The `Score` supplies predicates:

* `Post` : mark along row. Either a `Corner` or a gate endpoint.
* `Corner` : vertex **with** traversal choice. Bijection with composable
  pairs of legs meeting at a vertex. Their labels: `incoming`, `outgoing`.
* `Spot` : vertex (pulse location), canonical choice = cycle at a fork.
  Forget traversal choice by `place`.
* `Leg` : leg to successor post on same row.
* `Step` : short leg; both ends corners.

All of these have finsets of representatives (absolute tick in reference period).

`Hb.Socket.side`: unstable socket at low end,
stable at high end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code Hb

namespace Rig

/-! ## Coarse scheduling -/

inductive Bar where
  | gate (g : Gate)
  | link (e : Link)
  deriving Inhabited, DecidableEq

def Bar.Valid (c : Circuit) : Bar → Prop
  | .gate g => g ∈ c.gates
  | .link e => e ∈ c.links

attribute [simp] Bar.Valid.eq_1 Bar.Valid.eq_2

/-- Macroscopic timing, before the fine subdivision. K slots per period. -/
structure ScorePlan where
  c : Circuit
  K : ℤ
  cue : Bar → ℤ

namespace ScorePlan

variable (s : ScorePlan)

structure Good : Prop where
  valid : s.c.Valid
  size : 16 ≤ s.K
  bounds {b} : Bar.Valid s.c b → 8 ≤ s.cue b ∧ s.cue b ≤ s.K - 8
  spacing {b b'} : Bar.Valid s.c b → Bar.Valid s.c b' →
    |s.cue b - s.cue b'| < 4 → b = b'

/-- Slot with echo. -/
def beat (b : Bar) (z : ℤ) : ℤ := s.cue b + z * s.K

@[simp] lemma beat_zero (b : Bar) : s.beat b 0 = s.cue b := by simp [beat]

lemma beat_add (b : Bar) (z d : ℤ) :
    s.beat b (z + d) = s.beat b z + d * s.K := by rw [beat, beat, add_mul, add_assoc]

lemma Good.beat_spacing {s : ScorePlan} (hs : s.Good)
    {b b' : Bar} {z z' : ℤ} (hb : b.Valid s.c) (hb' : b'.Valid s.c)
    (h : |s.beat b z - s.beat b' z'| < 4) : b = b' ∧ z = z' := by
  unfold beat at h
  rcases abs_lt.mp h with ⟨h₁, h₂⟩
  have hk : 0 ≤ s.K := le_trans (by decide) hs.size
  rcases lt_trichotomy z z' with hz | hz | hz
  · have w := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hz) hk
    rw [add_mul, one_mul] at w
    have := hs.bounds hb
    have := hs.bounds hb'
    omega
  · subst z'
    rw [add_sub_add_right_eq_sub] at h
    exact ⟨hs.spacing hb hb' h, rfl⟩
  · have w := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hz) hk
    rw [add_mul, one_mul] at w
    have := hs.bounds hb
    have := hs.bounds hb'
    omega

end ScorePlan
end Rig

namespace Hb.Cord

def bar : Cord → Rig.Bar
  | .arm a => .gate a.gate
  | .link e => .link e

attribute [simp] bar.eq_1 bar.eq_2

lemma bar_valid {c : Circuit} {p : Cord} (hp : p ∈ c.cords) : p.bar.Valid c := by
  cases p with
  | arm => exact (c.mem_arms.mp (c.arm_mem_cords.mp hp)).1
  | link => exact c.link_mem_cords.mp hp

def low : Cord → Option Socket
  | .arm (.into t) => some (.arm (.into t))
  | .arm (.away _) => none
  | .link e => some (.link e .unstable)

attribute [simp] low.eq_1 low.eq_2 low.eq_3

def high : Cord → Option Socket
  | .arm (.into _) => none
  | .arm (.away g) => some (.arm (.away g))
  | .link e => some (.link e .stable)

attribute [simp] high.eq_1 high.eq_2 high.eq_3

lemma low_eq_some {p : Cord} {x : Socket} :
    p.low = some x ↔ x.cord = p ∧ x.side = .unstable := by
  rcases p with ⟨_ | _⟩ | _
  all_goals rcases x with ⟨_ | _⟩ | ⟨_, _ | _⟩ <;> simp [eq_comm]

lemma high_eq_some {p : Cord} {x : Socket} :
    p.high = some x ↔ x.cord = p ∧ x.side = .stable := by
  rcases p with ⟨_ | _⟩ | _
  all_goals rcases x with ⟨_ | _⟩ | ⟨_, _ | _⟩ <;> simp [eq_comm]

end Hb.Cord

namespace Rig

/-! ## Indexing -/

inductive Row where
  | cy (j : Node)
  | path (p : Cord) (z : ℤ)
  deriving Inhabited, DecidableEq

namespace Row

def shift (d : ℤ) : Row → Row
  | .cy j => .cy j
  | .path p z => .path p (z + d)

attribute [simp] shift.eq_1 shift.eq_2

@[simp] lemma shift_zero (r : Row) : r.shift 0 = r := by cases r <;> simp

lemma shift_add (r : Row) (a b : ℤ) :
    r.shift (a + b) = (r.shift a).shift b := by cases r <;> simp [add_assoc]

def Cycle : Row → Prop
  | .cy _ => True
  | .path .. => False

attribute [simp] Cycle.eq_1 Cycle.eq_2

def Trunk : Row → Prop
  | .cy _ => True
  | .path (.link _) _ => True
  | .path (.arm _) _ => False

attribute [simp] Trunk.eq_1 Trunk.eq_2 Trunk.eq_3

end Row

@[ext]
structure Tick where
  row : Row
  i : ℤ
  deriving Inhabited, DecidableEq

namespace Tick

def succ (t : Tick) : Tick := ⟨t.row, t.i + 1⟩
def pred (t : Tick) : Tick := ⟨t.row, t.i - 1⟩

@[simp] lemma succ_i (t : Tick) : t.succ.i = t.i + 1 := rfl
@[simp] lemma succ_row (t : Tick) : t.succ.row = t.row := rfl

lemma succ_mk (r : Row) (i : ℤ) : succ ⟨r, i⟩ = ⟨r, i + 1⟩ := rfl

@[simp] lemma pred_i (t : Tick) : t.pred.i = t.i - 1 := rfl
@[simp] lemma pred_row (t : Tick) : t.pred.row = t.row := rfl

lemma pred_mk (r : Row) (i : ℤ) : pred ⟨r, i⟩ = ⟨r, i - 1⟩ := rfl

@[simp] lemma succ_pred (t : Tick) : t.pred.succ = t := Tick.ext rfl (sub_add_cancel ..)
@[simp] lemma pred_succ (t : Tick) : t.succ.pred = t := Tick.ext rfl (add_sub_cancel_right ..)

end Tick

structure Score extends ScorePlan where
  n : ℤ

namespace Score

variable (s : Score)

structure Good : Prop extends s.toScorePlan.Good where
  length : 4 ≤ s.n
  even : Even s.n

/-- Period in ticks. -/
def N : ℤ := s.K * s.n

def shift (d : ℤ) (t : Tick) : Tick :=
  ⟨t.row.shift d, t.i + d * s.N⟩

/-- In reference period. -/
def Here (t : Tick) : Prop := 0 ≤ t.i ∧ t.i < s.N

def period (t : Tick) : ℤ := t.i / s.N

def rep (t : Tick) : Tick := s.shift (-s.period t) t

def center (b : Bar) (z : ℤ) : ℤ := s.beat b z * s.n

/-- First path vertex (low socket if present). -/
def lo (p : Cord) (z : ℤ) : ℤ :=
  if p.low = none then s.center p.bar z else s.center p.bar z - s.n

/-- Last path vertex (high socket if present). -/
def hi (p : Cord) (z : ℤ) : ℤ := s.lo p z + s.n

/-- First post; low end may be a gate. -/
def left (p : Cord) (z : ℤ) : ℤ :=
  if p.low = none then s.lo p z - 1 else s.lo p z

/-- Last post; high end may be a gate. -/
def right (p : Cord) (z : ℤ) : ℤ :=
  if p.high = none then s.hi p z + 1 else s.hi p z

def Post (t : Tick) : Prop := match t.row with
  | .cy j => j ∈ s.c.nodes
  | .path p z => p ∈ s.c.cords ∧ s.left p z ≤ t.i ∧ t.i ≤ s.right p z

def Corner (t : Tick) : Prop := match t.row with
  | .cy j => j ∈ s.c.nodes
  | .path p z => p ∈ s.c.cords ∧ s.lo p z ≤ t.i ∧ t.i ≤ s.hi p z

def Leg (t : Tick) : Prop := match t.row with
  | .cy j => j ∈ s.c.nodes
  | .path p z => p ∈ s.c.cords ∧ s.left p z ≤ t.i ∧ t.i < s.right p z

def Step (t : Tick) : Prop := match t.row with
  | .cy j => j ∈ s.c.nodes
  | .path p z => p ∈ s.c.cords ∧ s.lo p z ≤ t.i ∧ t.i < s.hi p z

/-- Socket at this aperture (path traversal only). -/
def socket (t : Tick) : Option Socket := match t.row with
  | .cy _ => none
  | .path p z =>
    if t.i = s.lo p z then p.low else if t.i = s.hi p z then p.high else none

/-- Canonical vertex. Identity also at gate ends; gate ends belonging to
different arms of a gate are *not* identified here. -/
def place (t : Tick) : Tick :=
  ⟨(match s.socket t with
    | some x => .cy (x.bridge s.c)
    | none => t.row), t.i⟩

def Spot (t : Tick) : Prop := s.Corner t ∧ s.socket t = none

/-- Incoming leg at a corner. -/
def incoming (t : Tick) : Tick :=
  if (s.socket t).map Socket.side = some .unstable then (s.place t).pred else t.pred

/-- Outgoing leg at a corner. -/
def outgoing (t : Tick) : Tick :=
  if (s.socket t).map Socket.side = some .stable then s.place t else t

/-- Forward adjacency of vertices by short edge. -/
def Adj (t u : Tick) : Prop :=
  ∃ l, s.Step l ∧ s.place l = t ∧ s.place l.succ = u

def switch (x : Socket) (z : ℤ) : ℤ :=
  if x.side = .unstable then s.lo x.cord z else s.hi x.cord z

/-- The path traversal at a socket. -/
def aperture (x : Socket) (z : ℤ) : Tick :=
  ⟨.path x.cord z, s.switch x z⟩

/-- The cycle vertex at a socket. -/
def fork (x : Socket) (z : ℤ) : Tick :=
  ⟨.cy (x.bridge s.c), s.switch x z⟩

/-- Terminal of arm, i.e. vertex at end of terminal leg. -/
def terminal (a : Arm) (z : ℤ) : Tick :=
  ⟨.path (.arm a) z, s.center (.gate a.gate) z⟩

/-- Terminal leg. -/
def armLeg (a : Arm) (z : ℤ) : Tick := match a with
  | .into _ => s.terminal a z
  | .away _ => (s.terminal a z).pred

/-- Gate end of terminal leg. -/
def gate (a : Arm) (z : ℤ) : Tick := match a with
  | .into _ => (s.terminal a z).succ
  | .away _ => (s.terminal a z).pred

def rows : Finset Row :=
  s.c.nodes.image Row.cy ∪ s.c.cords.image (fun p => Row.path p 0)

def ticks : Finset Tick :=
  s.rows.biUnion fun r => (Finset.Ico (0 : ℤ) s.N).image (Tick.mk r)

open Classical in def posts : Finset Tick := s.ticks.filter s.Post
open Classical in def corners : Finset Tick := s.ticks.filter s.Corner
open Classical in def legs : Finset Tick := s.ticks.filter s.Leg
open Classical in def steps : Finset Tick := s.ticks.filter s.Step
open Classical in def spots : Finset Tick := s.ticks.filter s.Spot

/-! ## Basic lemmas -/

variable {j : Node} {p : Cord} {z i : ℤ}

@[simp] lemma post_cy :
    s.Post ⟨.cy j, i⟩ ↔ j ∈ s.c.nodes := Iff.rfl

lemma post_path :
    s.Post ⟨.path p z, i⟩ ↔ p ∈ s.c.cords ∧ s.left p z ≤ i ∧ i ≤ s.right p z := Iff.rfl

@[simp] lemma corner_cy :
    s.Corner ⟨.cy j, i⟩ ↔ j ∈ s.c.nodes := Iff.rfl

lemma corner_path :
    s.Corner ⟨.path p z, i⟩ ↔ p ∈ s.c.cords ∧ s.lo p z ≤ i ∧ i ≤ s.hi p z := Iff.rfl

@[simp] lemma leg_cy :
    s.Leg ⟨.cy j, i⟩ ↔ j ∈ s.c.nodes := Iff.rfl

lemma leg_path :
    s.Leg ⟨.path p z, i⟩ ↔ p ∈ s.c.cords ∧ s.left p z ≤ i ∧ i < s.right p z := Iff.rfl

@[simp] lemma step_cy :
    s.Step ⟨.cy j, i⟩ ↔ j ∈ s.c.nodes := Iff.rfl

lemma step_path :
    s.Step ⟨.path p z, i⟩ ↔ p ∈ s.c.cords ∧ s.lo p z ≤ i ∧ i < s.hi p z := Iff.rfl

@[simp] lemma spot_cy :
    s.Spot ⟨.cy j, i⟩ ↔ j ∈ s.c.nodes :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

@[simp] lemma socket_cy (j : Node) (i : ℤ) :
    s.socket ⟨.cy j, i⟩ = none := rfl

lemma socket_path :
    s.socket ⟨.path p z, i⟩ =
      if i = s.lo p z then p.low else if i = s.hi p z then p.high else none := rfl

@[simp] lemma place_cy (j : Node) (i : ℤ) :
    s.place ⟨.cy j, i⟩ = ⟨.cy j, i⟩ := rfl

@[simp] lemma place_i (t : Tick) : (s.place t).i = t.i := rfl

@[simp] lemma incoming_cy (j : Node) (i : ℤ) :
    s.incoming ⟨.cy j, i⟩ = ⟨.cy j, i - 1⟩ := rfl

@[simp] lemma outgoing_cy (j : Node) (i : ℤ) :
    s.outgoing ⟨.cy j, i⟩ = ⟨.cy j, i⟩ := rfl

@[simp] lemma incoming_i (t : Tick) : (s.incoming t).i = t.i - 1 := by
  unfold incoming; split <;> rfl

@[simp] lemma outgoing_i (t : Tick) : (s.outgoing t).i = t.i := by
  unfold outgoing; split <;> rfl

lemma hi_eq (p : Cord) (z : ℤ) : s.hi p z = s.lo p z + s.n := rfl

lemma left_le_lo (p : Cord) (z : ℤ) : s.left p z ≤ s.lo p z := by
  unfold left; split <;> omega

lemma hi_le_right (p : Cord) (z : ℤ) : s.hi p z ≤ s.right p z := by
  unfold right; split <;> omega

private lemma ends_iff {P : Prop} {a b i : ℤ} :
    P ∧ a ≤ i ∧ i < b ↔ (P ∧ a ≤ i ∧ i ≤ b) ∧ (P ∧ a ≤ i + 1 ∧ i + 1 ≤ b) := by
  by_cases h : P
  · simp only [h, true_and]
    omega
  · simp [h]

lemma leg_iff {t : Tick} : s.Leg t ↔ s.Post t ∧ s.Post t.succ := by
  rcases t with ⟨_ | _, i⟩
  · simp [Tick.succ_mk]
  · rw [Tick.succ_mk, leg_path, post_path, post_path]; exact ends_iff

lemma step_iff {t : Tick} : s.Step t ↔ s.Corner t ∧ s.Corner t.succ := by
  rcases t with ⟨_ | _, i⟩
  · simp [Tick.succ_mk]
  · rw [Tick.succ_mk, step_path, corner_path, corner_path]; exact ends_iff

variable {s} {t : Tick}

lemma Corner.post (h : s.Corner t) : s.Post t := by
  rcases t with ⟨_ | _, i⟩
  · exact h
  · rw [corner_path] at h
    exact (post_path _).mpr
      ⟨h.1, (s.left_le_lo ..).trans h.2.1, h.2.2.trans (s.hi_le_right ..)⟩

lemma Leg.start (h : s.Leg t) : s.Post t := (s.leg_iff.mp h).1
lemma Leg.finish (h : s.Leg t) : s.Post t.succ := (s.leg_iff.mp h).2
lemma Step.start (h : s.Step t) : s.Corner t := (s.step_iff.mp h).1
lemma Step.finish (h : s.Step t) : s.Corner t.succ := (s.step_iff.mp h).2

lemma Step.leg (h : s.Step t) : s.Leg t :=
  s.leg_iff.mpr ⟨h.start.post, h.finish.post⟩

lemma Spot.corner (h : s.Spot t) : s.Corner t := h.1

lemma place_of_socket_none (h : s.socket t = none) : s.place t = t := by
  rw [place, h]

lemma place_of_socket_some {x : Socket} (h : s.socket t = some x) :
    s.place t = ⟨.cy (x.bridge s.c), t.i⟩ := by rw [place, h]

lemma Spot.fixed (h : s.Spot t) : s.place t = t := place_of_socket_none h.2

lemma Spot.incoming (h : s.Spot t) : s.incoming t = t.pred := by simp [Score.incoming, h.2]

lemma Spot.outgoing (h : s.Spot t) : s.outgoing t = t := by simp [Score.outgoing, h.2]

variable (s)

@[simp] lemma socket_place (t : Tick) : s.socket (s.place t) = none := by
  cases h : s.socket t with
  | none => rw [place_of_socket_none h, h]
  | some => rw [place_of_socket_some h]; rfl

@[simp] lemma place_place (t : Tick) : s.place (s.place t) = s.place t :=
  place_of_socket_none (s.socket_place t)

lemma place_incoming (t : Tick) : s.place (s.incoming t).succ = s.place t := by
  unfold incoming
  split
  · rw [Tick.succ_pred, place_place]
  · rw [Tick.succ_pred]

lemma place_outgoing (t : Tick) : s.place (s.outgoing t) = s.place t := by
  unfold outgoing
  split
  · exact s.place_place t
  · rfl

/-! ## Echo algebra -/

lemma shift_mk (d : ℤ) (r : Row) (i : ℤ) :
    s.shift d ⟨r, i⟩ = ⟨r.shift d, i + d * s.N⟩ := rfl

@[simp] lemma shift_row (d : ℤ) (t : Tick) : (s.shift d t).row = t.row.shift d := rfl
@[simp] lemma shift_i (d : ℤ) (t : Tick) : (s.shift d t).i = t.i + d * s.N := rfl

@[simp] lemma shift_zero (t : Tick) : s.shift 0 t = t := Tick.ext (by simp) (by simp)

lemma shift_add (a b : ℤ) (t : Tick) :
    s.shift (a + b) t = s.shift b (s.shift a t) := by
  refine Tick.ext (Row.shift_add ..) ?_
  rw [shift_i, shift_i, shift_i, add_mul, add_assoc]

@[simp] lemma shift_shift_neg (d : ℤ) (t : Tick) : s.shift d (s.shift (-d) t) = t := by
  rw [← shift_add, neg_add_cancel, shift_zero]

@[simp] lemma shift_neg_shift (d : ℤ) (t : Tick) : s.shift (-d) (s.shift d t) = t := by
  rw [← shift_add, add_neg_cancel, shift_zero]

lemma shift_injective (d : ℤ) : Function.Injective (s.shift d) :=
  Function.LeftInverse.injective (s.shift_neg_shift d)

@[simp] lemma succ_shift (d : ℤ) (t : Tick) : (s.shift d t).succ = s.shift d t.succ :=
  Tick.ext rfl (add_right_comm ..)

@[simp] lemma pred_shift (d : ℤ) (t : Tick) : (s.shift d t).pred = s.shift d t.pred :=
  Tick.ext rfl (add_right_comm ..)

lemma center_add (b : Bar) (z d : ℤ) :
    s.center b (z + d) = s.center b z + d * s.N := by
  rw [center, s.toScorePlan.beat_add, add_mul, mul_assoc]
  rfl

lemma lo_add (p : Cord) (z d : ℤ) :
    s.lo p (z + d) = s.lo p z + d * s.N := by
  rw [lo, lo, center_add]; split <;> omega

lemma hi_add (p : Cord) (z d : ℤ) :
    s.hi p (z + d) = s.hi p z + d * s.N := by
  rw [hi, hi, lo_add, add_right_comm]

lemma left_add (p : Cord) (z d : ℤ) :
    s.left p (z + d) = s.left p z + d * s.N := by
  rw [left, left, lo_add]; split <;> omega

lemma right_add (p : Cord) (z d : ℤ) :
    s.right p (z + d) = s.right p z + d * s.N := by
  rw [right, right, hi_add]; split <;> omega

lemma switch_add (x : Socket) (z d : ℤ) :
    s.switch x (z + d) = s.switch x z + d * s.N := by
  rw [switch, switch, lo_add, hi_add]; split <;> rfl

lemma aperture_add (x : Socket) (z d : ℤ) :
    s.aperture x (z + d) = s.shift d (s.aperture x z) :=
  Tick.ext rfl (s.switch_add ..)

lemma fork_add (x : Socket) (z d : ℤ) :
    s.fork x (z + d) = s.shift d (s.fork x z) :=
  Tick.ext rfl (s.switch_add ..)

lemma terminal_add (a : Arm) (z d : ℤ) :
    s.terminal a (z + d) = s.shift d (s.terminal a z) :=
  Tick.ext rfl (s.center_add ..)

lemma armLeg_add (a : Arm) (z d : ℤ) :
    s.armLeg a (z + d) = s.shift d (s.armLeg a z) := by
  cases a <;> simp [armLeg, terminal_add]

lemma gate_add (a : Arm) (z d : ℤ) :
    s.gate a (z + d) = s.shift d (s.gate a z) := by
  cases a <;> simp [gate, terminal_add]

@[simp] lemma post_shift (d : ℤ) (t : Tick) : s.Post (s.shift d t) ↔ s.Post t := by
  rcases t with ⟨_ | _, i⟩
  · rfl
  · simp [shift_mk, post_path, left_add, right_add]

@[simp] lemma corner_shift (d : ℤ) (t : Tick) : s.Corner (s.shift d t) ↔ s.Corner t := by
  rcases t with ⟨_ | _, i⟩
  · rfl
  · simp [shift_mk, corner_path, lo_add, hi_add]

@[simp] lemma leg_shift (d : ℤ) (t : Tick) : s.Leg (s.shift d t) ↔ s.Leg t := by
  rw [leg_iff, succ_shift, post_shift, post_shift, ← leg_iff]

@[simp] lemma step_shift (d : ℤ) (t : Tick) : s.Step (s.shift d t) ↔ s.Step t := by
  rw [step_iff, succ_shift, corner_shift, corner_shift, ← step_iff]

@[simp] lemma socket_shift (d : ℤ) (t : Tick) : s.socket (s.shift d t) = s.socket t := by
  rcases t with ⟨_ | _, i⟩
  · rfl
  · simp [shift_mk, socket_path, lo_add, hi_add]

@[simp] lemma spot_shift (d : ℤ) (t : Tick) : s.Spot (s.shift d t) ↔ s.Spot t := by
  simp only [Spot, corner_shift, socket_shift]

@[simp] lemma place_shift (d : ℤ) (t : Tick) :
    s.place (s.shift d t) = s.shift d (s.place t) := by
  rw [place, place, socket_shift]
  cases s.socket t <;> rfl

@[simp] lemma incoming_shift (d : ℤ) (t : Tick) :
    s.incoming (s.shift d t) = s.shift d (s.incoming t) := by
  rw [incoming, incoming, socket_shift, place_shift]
  split <;> rw [pred_shift]

@[simp] lemma outgoing_shift (d : ℤ) (t : Tick) :
    s.outgoing (s.shift d t) = s.shift d (s.outgoing t) := by
  rw [outgoing, outgoing, socket_shift, place_shift]
  split <;> rfl

lemma shift_rep (t : Tick) : s.shift (s.period t) (s.rep t) = t :=
  s.shift_shift_neg ..

@[simp] lemma socket_rep (t : Tick) : s.socket (s.rep t) = s.socket t :=
  s.socket_shift ..

lemma period_place (t : Tick) : s.period (s.place t) = s.period t := rfl

lemma place_rep (t : Tick) : s.place (s.rep t) = s.rep (s.place t) :=
  s.place_shift ..

@[simp] lemma post_rep (t : Tick) : s.Post (s.rep t) ↔ s.Post t :=
  s.post_shift ..

@[simp] lemma corner_rep (t : Tick) : s.Corner (s.rep t) ↔ s.Corner t :=
  s.corner_shift ..

@[simp] lemma leg_rep (t : Tick) : s.Leg (s.rep t) ↔ s.Leg t :=
  s.leg_shift ..

@[simp] lemma step_rep (t : Tick) : s.Step (s.rep t) ↔ s.Step t :=
  s.step_shift ..

@[simp] lemma spot_rep (t : Tick) : s.Spot (s.rep t) ↔ s.Spot t :=
  s.spot_shift ..

/-! ## Arithmetic for good scores -/

namespace Good

variable {s} (hs : s.Good)
include hs

lemma n_pos : 0 < s.n := lt_of_lt_of_le (by decide) hs.length
lemma N_pos : 0 < s.N := mul_pos (lt_of_lt_of_le (by decide) hs.size) hs.n_pos

lemma N_even : Even s.N := hs.even.mul_left _

lemma center_even (b : Bar) (z : ℤ) : Even (s.center b z) :=
  hs.even.mul_left _

lemma lo_even (p : Cord) (z : ℤ) : Even (s.lo p z) := by
  unfold lo; split
  · exact hs.center_even ..
  · exact (hs.center_even ..).sub hs.even

lemma hi_even (p : Cord) (z : ℤ) : Even (s.hi p z) :=
  (hs.lo_even ..).add hs.even

lemma switch_even (x : Socket) (z : ℤ) : Even (s.switch x z) := by
  unfold switch; split
  · exact hs.lo_even ..
  · exact hs.hi_even ..

lemma lo_lt_hi (p : Cord) (z : ℤ) : s.lo p z < s.hi p z :=
  lt_add_of_pos_right _ hs.n_pos

lemma post_bounds : s.Post ⟨.path p z, i⟩ →
    s.center p.bar z - s.n - 1 ≤ i ∧ i ≤ s.center p.bar z + s.n + 1 := by
  rw [post_path]
  rintro ⟨-, l, r⟩
  have hn := hs.n_pos
  constructor
  · apply le_trans _ l
    unfold left lo
    split <;> omega
  · apply le_trans r
    unfold right hi lo
    split <;> split <;> omega

lemma center_bounds {b : Bar} (hb : b.Valid s.c) (z : ℤ) :
    z * s.N + 8 * s.n ≤ s.center b z ∧
    s.center b z ≤ z * s.N + s.N - 8 * s.n := by
  have l := mul_le_mul_of_nonneg_right (hs.bounds hb).1 hs.n_pos.le
  have r := mul_le_mul_of_nonneg_right (hs.bounds hb).2 hs.n_pos.le
  rw [sub_mul] at r
  rw [center, ScorePlan.beat, add_mul, mul_assoc]
  unfold N
  omega

/-- Thus different bars, or different lifts thereof, have well-separated
tick intervals (including gate ends). -/
lemma post_spacing {p' : Cord} {z' i' : ℤ} (h : s.Post ⟨.path p z, i⟩)
    (h' : s.Post ⟨.path p' z', i'⟩) (hd : |i - i'| ≤ s.n) :
    p.bar = p'.bar ∧ z = z' := by
  have ha := hs.post_bounds h
  have ha' := hs.post_bounds h'
  apply hs.toGood.beat_spacing (Cord.bar_valid h.1) (Cord.bar_valid h'.1)
  apply lt_of_mul_lt_mul_right _ hs.n_pos.le
  rw [← abs_of_pos hs.n_pos, ← abs_mul, abs_of_pos hs.n_pos, sub_mul]
  apply abs_lt.mpr
  unfold center at ha ha'
  have := hs.length
  rcases abs_le.mp hd with ⟨_, _⟩
  omega

lemma period_zero : s.period t = 0 ↔ s.Here t := by
  rw [period, Int.ediv_eq_iff_of_pos hs.N_pos, zero_mul, zero_add]
  rfl

lemma period_shift (d : ℤ) (t : Tick) :
    s.period (s.shift d t) = s.period t + d :=
  Int.add_mul_ediv_right _ _ hs.N_pos.ne'

lemma period_rep (t : Tick) : s.period (s.rep t) = 0 := by
  rw [rep, hs.period_shift, add_neg_cancel]

lemma rep_here (t : Tick) : s.Here (s.rep t) :=
  hs.period_zero.mp (hs.period_rep t)

lemma rep_of_here (h : s.Here t) : s.rep t = t := by
  rw [rep, hs.period_zero.mpr h, neg_zero, shift_zero]

lemma rep_rep (t : Tick) : s.rep (s.rep t) = s.rep t :=
  hs.rep_of_here (hs.rep_here t)

lemma rep_shift (d : ℤ) (t : Tick) : s.rep (s.shift d t) = s.rep t := by
  rw [rep, hs.period_shift, ← shift_add, show d + -(s.period t + d) = -s.period t by omega]
  rfl

lemma period_path (h : s.Post ⟨.path p z, i⟩) :
    s.period ⟨.path p z, i⟩ = z := by
  apply (Int.ediv_eq_iff_of_pos hs.N_pos).mpr
  change z * s.N ≤ i ∧ i < _
  have := hs.center_bounds (Cord.bar_valid h.1) z
  have := hs.post_bounds h
  have := hs.n_pos
  omega

lemma here_path (h : s.Post ⟨.path p z, i⟩) :
    s.Here ⟨.path p z, i⟩ ↔ z = 0 := by rw [← hs.period_zero, hs.period_path h]

end Good

/-! ## Finite representatives -/

@[simp] lemma cy_mem_rows :
    Row.cy j ∈ s.rows ↔ j ∈ s.c.nodes := by simp [rows]

@[simp] lemma path_mem_rows :
    Row.path p z ∈ s.rows ↔ p ∈ s.c.cords ∧ z = 0 := by
  simp [rows, eq_comm]

lemma mem_ticks : t ∈ s.ticks ↔ t.row ∈ s.rows ∧ s.Here t := by
  rcases t with ⟨r, i⟩
  simp [ticks, Here]

namespace Good

variable {s} (hs : s.Good)
include hs

lemma post_mem_ticks (h : s.Post t) : t ∈ s.ticks ↔ s.Here t := by
  rw [mem_ticks, and_iff_right_iff_imp]
  rcases t with ⟨_ | _, i⟩
  · exact fun _ => s.cy_mem_rows.mpr h
  · exact fun he => s.path_mem_rows.mpr ⟨h.1, (hs.here_path h).mp he⟩

private lemma mem_filter {P : Tick → Prop} [DecidablePred P] (hp : P t → s.Post t) :
    t ∈ s.ticks.filter P ↔ P t ∧ s.Here t := by
  rw [Finset.mem_filter, and_comm]
  exact and_congr_right fun ht => hs.post_mem_ticks (hp ht)

open Classical

lemma mem_posts : t ∈ s.posts ↔ s.Post t ∧ s.Here t := by
  unfold posts
  exact hs.mem_filter (fun h => h)

lemma rep_mem_posts : s.rep t ∈ s.posts ↔ s.Post t := by
  rw [hs.mem_posts, post_rep, and_iff_left (hs.rep_here t)]

lemma mem_corners : t ∈ s.corners ↔ s.Corner t ∧ s.Here t := by
  unfold corners
  exact hs.mem_filter (fun h => h.post)

lemma rep_mem_corners : s.rep t ∈ s.corners ↔ s.Corner t := by
  rw [hs.mem_corners, corner_rep, and_iff_left (hs.rep_here t)]

lemma mem_legs : t ∈ s.legs ↔ s.Leg t ∧ s.Here t := by
  unfold legs
  exact hs.mem_filter (fun h => h.start)

lemma rep_mem_legs : s.rep t ∈ s.legs ↔ s.Leg t := by
  rw [hs.mem_legs, leg_rep, and_iff_left (hs.rep_here t)]

lemma mem_steps : t ∈ s.steps ↔ s.Step t ∧ s.Here t := by
  unfold steps
  exact hs.mem_filter (fun h => h.start.post)

lemma rep_mem_steps : s.rep t ∈ s.steps ↔ s.Step t := by
  rw [hs.mem_steps, step_rep, and_iff_left (hs.rep_here t)]

lemma mem_spots : t ∈ s.spots ↔ s.Spot t ∧ s.Here t := by
  unfold spots
  exact hs.mem_filter (fun h => h.corner.post)

lemma rep_mem_spots : s.rep t ∈ s.spots ↔ s.Spot t := by
  rw [hs.mem_spots, spot_rep, and_iff_left (hs.rep_here t)]

end Good

/-! ## Forks

Along a cycle there is just one fork occurrence per lifted valid socket
attached to that cycle; these occurrences are disjoint.
-/

variable {x y : Socket}

lemma switch_lo (h : x.side = .unstable) (z : ℤ) :
    s.switch x z = s.lo x.cord z :=
  ite_eq_left h

lemma switch_hi (h : x.side = .stable) (z : ℤ) :
    s.switch x z = s.hi x.cord z :=
  ite_eq_right (by rw [h]; decide)

lemma socket_eq_some (h : s.socket t = some x) : ∃ z, t = s.aperture x z := by
  rcases t with ⟨_ | ⟨p, z⟩, i⟩
  · contradiction
  · refine ⟨z, ?_⟩
    rw [socket_path] at h
    split at h
    next hl =>
      rcases Cord.low_eq_some.mp h with ⟨rfl, hu⟩
      rw [hl, aperture, s.switch_lo hu]
    next =>
      split at h
      next hr =>
        rcases Cord.high_eq_some.mp h with ⟨rfl, hu⟩
        rw [hr, aperture, s.switch_hi hu]
      contradiction

lemma aperture_ne_fork (x : Socket) (z : ℤ) :
    s.aperture x z ≠ s.fork x z := by
  intro e
  have : Row.path x.cord z = .cy (x.bridge s.c) := congrArg Tick.row e
  contradiction

lemma Post.socket_mem {s : Score} (ht : s.Post t) (h : s.socket t = some x) :
    x ∈ s.c.sockets := by
  obtain ⟨z, rfl⟩ := s.socket_eq_some h
  exact s.c.mem_sockets.mpr ht.1

/-- A stable socket uses the right endpoint. -/
lemma right_stable (h : x.side = .stable) (z : ℤ) :
    s.right x.cord z = s.switch x z := by
  have hr := Cord.high_eq_some.mpr ⟨rfl, h⟩
  rw [right, hr, ite_eq_right (by simp), s.switch_hi h]

lemma left_unstable (h : x.side = .unstable) (z : ℤ) :
    s.left x.cord z = s.switch x z := by
  have hl := Cord.low_eq_some.mpr ⟨rfl, h⟩
  rw [left, hl, ite_eq_right (by simp), s.switch_lo h]

namespace Good

variable {s} (hs : s.Good) {z' : ℤ}
include hs

lemma fork_spot (hx : x ∈ s.c.sockets) (z : ℤ) : s.Spot (s.fork x z) :=
  s.spot_cy.mpr (hs.valid.socket_bridge hx)

lemma aperture_corner (hx : x ∈ s.c.sockets) (z : ℤ) : s.Corner (s.aperture x z) := by
  rw [aperture, corner_path]
  refine ⟨s.c.mem_sockets.mp hx, ?_⟩
  unfold switch
  split
  · exact ⟨le_rfl, (hs.lo_lt_hi ..).le⟩
  · exact ⟨(hs.lo_lt_hi ..).le, le_rfl⟩

lemma socket_aperture (x : Socket) (z : ℤ) : s.socket (s.aperture x z) = some x := by
  rw [aperture, socket_path]
  cases h : x.side with
  | stable =>
    rw [s.switch_hi h, ite_eq_right (hs.lo_lt_hi ..).ne', ite_eq_left rfl]
    exact Cord.high_eq_some.mpr ⟨rfl, h⟩
  | unstable =>
    rw [s.switch_lo h, ite_eq_left rfl]
    exact Cord.low_eq_some.mpr ⟨rfl, h⟩

lemma place_aperture (x : Socket) (z : ℤ) : s.place (s.aperture x z) = s.fork x z :=
  place_of_socket_some (hs.socket_aperture x z)

lemma period_aperture (hx : x ∈ s.c.sockets) (z : ℤ) : s.period (s.aperture x z) = z :=
  hs.period_path (hs.aperture_corner hx z).post

lemma period_fork (hx : x ∈ s.c.sockets) (z : ℤ) : s.period (s.fork x z) = z :=
  hs.period_aperture hx z

lemma aperture_inj (e : s.aperture x z = s.aperture y z') : x = y ∧ z = z' := by
  have he := congrArg s.socket e
  rw [hs.socket_aperture, hs.socket_aperture] at he
  have hr : Row.path x.cord z = .path y.cord z' := congrArg Tick.row e
  exact ⟨Option.some.inj he, (Row.path.inj hr).2⟩

lemma place_spot (h : s.Corner t) : s.Spot (s.place t) := by
  cases hx : s.socket t with
  | none =>
    rw [place_of_socket_none hx]
    exact ⟨h, hx⟩
  | some x =>
    have hxs := h.post.socket_mem hx
    obtain ⟨z, rfl⟩ := s.socket_eq_some hx
    rw [hs.place_aperture]
    exact hs.fork_spot hxs z

/-- Distinct attachments are separated even quantitatively (except that
different cycles can have attachments at the same time). -/
lemma switch_spacing (hx : x ∈ s.c.sockets) (hy : y ∈ s.c.sockets)
    (hb : x.bridge s.c = y.bridge s.c)
    (hd : |s.switch x z - s.switch y z'| ≤ s.n) :
    x = y ∧ z = z' := by
  obtain ⟨he, rfl⟩ := hs.post_spacing
    (hs.aperture_corner hx z).post (hs.aperture_corner hy z').post hd
  refine ⟨?_, rfl⟩
  cases x with
  | arm a =>
    cases y with
    | link => contradiction
    | arm b =>
      cases a <;> cases b
      · exact congrArg (Socket.arm ∘ Arm.into) (Node.tail.inj hb).1
      · contradiction
      · contradiction
      · exact congrArg (Socket.arm ∘ Arm.away) (Node.head.inj hb).1
  | link e s₀ =>
    cases y with
    | arm => contradiction
    | link e' s₁ =>
      cases Bar.link.inj he
      have hne : e.src ≠ e.dst :=
        (s.c.reaches_link (s.c.link_mem_sockets.mp hx)).2
      cases s₀ <;> cases s₁
      · rfl
      · exact (hne hb.symm).elim
      · exact (hne hb).elim
      · rfl

lemma fork_inj (hx : x ∈ s.c.sockets) (hy : y ∈ s.c.sockets)
    (e : s.fork x z = s.fork y z') : x = y ∧ z = z' := by
  have hb : Row.cy (x.bridge s.c) = .cy (y.bridge s.c) := congrArg Tick.row e
  have hi : s.switch x z = s.switch y z' := congrArg Tick.i e
  apply hs.switch_spacing hx hy (Row.cy.inj hb)
  rw [hi, sub_self, abs_zero]
  exact hs.n_pos.le

lemma even_of_socket (h : s.socket t = some x) : Even t.i := by
  obtain ⟨_, rfl⟩ := s.socket_eq_some h
  exact hs.switch_even ..

lemma socket_of_odd (h : Odd t.i) : s.socket t = none := by
  cases hx : s.socket t with
  | none => rfl
  | some => exact (Int.not_even_iff_odd.mpr h (hs.even_of_socket hx)).elim

lemma place_of_odd (h : Odd t.i) : s.place t = t :=
  place_of_socket_none (hs.socket_of_odd h)

/-- In particular the ordered pair of endpoint vertices determines a step. -/
lemma leg_inj {u : Tick} (hl : s.place t = s.place u)
    (hr : s.place t.succ = s.place u.succ) : t = u := by
  have hi : t.i = u.i := by simpa only [place_i] using congrArg Tick.i hl
  rcases Int.even_or_odd t.i with he | ho
  · have he' : Even u.i := hi ▸ he
    rw [hs.place_of_odd he.add_one, hs.place_of_odd he'.add_one] at hr
    simpa only [Tick.pred_succ] using congrArg Tick.pred hr
  · rw [hs.place_of_odd ho, hs.place_of_odd (hi ▸ ho)] at hl
    exact hl

end Good

/-! ## Traversals -/

variable {s}

/-- Basic classification into a pulse spot or a path aperture. -/
lemma Corner.cases (h : s.Corner t) :
    s.Spot t ∨ ∃ x ∈ s.c.sockets, ∃ z, t = s.aperture x z := by
  cases hx : s.socket t with
  | none => exact Or.inl ⟨h, hx⟩
  | some x => exact Or.inr ⟨x, h.post.socket_mem hx, s.socket_eq_some hx⟩

lemma Leg.stable_blocked (h : s.Leg t) :
    (s.socket t).map Socket.side ≠ some .stable := by
  intro hb
  obtain ⟨x, he, hu⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨z, rfl⟩ := s.socket_eq_some he
  exact (lt_irrefl (s.switch x z)) (lt_of_lt_of_eq h.2.2 (s.right_stable hu z))

lemma Leg.unstable_blocked (h : s.Leg t) :
    (s.socket t.succ).map Socket.side ≠ some .unstable := by
  intro hb
  obtain ⟨x, he, hu⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨z, e⟩ := s.socket_eq_some he
  have ht := congrArg Tick.pred e
  rw [Tick.pred_succ] at ht
  subst t
  rw [aperture, Tick.pred_mk, leg_path, s.left_unstable hu] at h
  omega

/-- The native traversal at either end of a leg uses that leg. -/
lemma Leg.outgoing (h : s.Leg t) : s.outgoing t = t := ite_eq_right h.stable_blocked

lemma Leg.incoming (h : s.Leg t) : s.incoming t.succ = t := by
  rw [Score.incoming, ite_eq_right h.unstable_blocked, Tick.pred_succ]

namespace Good

variable (hs : s.Good)
include hs

omit hs in
private lemma native_left (h : s.Corner t)
    (hnb : (s.socket t).map Socket.side ≠ some .unstable) :
    s.Leg t.pred := by
  rcases t with ⟨_ | ⟨p, z⟩, i⟩
  · exact h
  rw [corner_path] at h
  rw [Tick.pred_mk, leg_path]
  obtain ⟨hp, l, r⟩ := h
  have := s.hi_le_right p z
  refine ⟨hp, ?_, by omega⟩
  rcases l.eq_or_lt with he | hl
  · subst i
    cases ht : p.low with
    | none => rw [left, ite_eq_left ht]
    | some x =>
      apply (hnb _).elim
      rw [socket_path, ite_eq_left rfl, ht, Option.map_some, (Cord.low_eq_some.mp ht).2]
  · have := s.left_le_lo p z
    omega

private lemma native_right (h : s.Corner t)
    (hnb : (s.socket t).map Socket.side ≠ some .stable) :
    s.Leg t := by
  rcases t with ⟨_ | ⟨p, z⟩, i⟩
  · exact h
  rw [corner_path] at h
  rw [leg_path]
  obtain ⟨hp, l, r⟩ := h
  refine ⟨hp, (s.left_le_lo ..).trans l, ?_⟩
  rcases r.eq_or_lt with he | hr
  · subst i
    cases ht : p.high with
    | none => rw [right, ite_eq_left ht]; omega
    | some x =>
      apply (hnb _).elim
      rw [socket_path, ite_eq_right (hs.lo_lt_hi ..).ne', ite_eq_left rfl, ht, Option.map_some,
        (Cord.high_eq_some.mp ht).2]
  · exact hr.trans_le (s.hi_le_right ..)

lemma incoming_leg (h : s.Corner t) : s.Leg (s.incoming t) := by
  unfold incoming
  split
  next =>
    apply native_left (hs.place_spot h).corner
    rw [socket_place]; exact nofun
  next hu => exact native_left h hu

lemma outgoing_leg (h : s.Corner t) : s.Leg (s.outgoing t) := by
  unfold outgoing
  split
  next =>
    apply hs.native_right (hs.place_spot h).corner
    rw [socket_place]; exact nofun
  next hu => exact hs.native_right h hu

lemma incoming_corner (h : s.Corner t) : s.Corner (s.incoming t).succ := by
  unfold incoming
  split
  · rw [Tick.succ_pred]; exact (hs.place_spot h).corner
  · rw [Tick.succ_pred]; exact h

lemma outgoing_corner (h : s.Corner t) : s.Corner (s.outgoing t) := by
  unfold outgoing
  split
  · exact (hs.place_spot h).corner
  · exact h

lemma incoming_aperture (x : Socket) (z : ℤ) :
    s.incoming (s.aperture x z) =
      if x.side = .unstable then (s.fork x z).pred else (s.aperture x z).pred := by
  simp only [incoming, hs.socket_aperture, Option.map_some, Option.some.injEq, hs.place_aperture]

lemma outgoing_aperture (x : Socket) (z : ℤ) :
    s.outgoing (s.aperture x z) =
      if x.side = .stable then s.fork x z else s.aperture x z := by
  simp only [outgoing, hs.socket_aperture, Option.map_some, Option.some.injEq, hs.place_aperture]

lemma incoming_step_aperture (hx : x ∈ s.c.sockets) (z : ℤ) :
    s.Step (s.incoming (s.aperture x z)) := by
  rw [hs.incoming_aperture]
  cases hu : x.side with
  | unstable =>
    rw [ite_eq_left rfl]
    exact (hs.fork_spot hx z).1
  | stable =>
    rw [ite_eq_right (by decide), aperture, s.switch_hi hu, Tick.pred_mk, step_path]
    have := hs.lo_lt_hi x.cord z
    exact ⟨s.c.mem_sockets.mp hx, by omega, by omega⟩

lemma outgoing_step_aperture (hx : x ∈ s.c.sockets) (z : ℤ) :
    s.Step (s.outgoing (s.aperture x z)) := by
  rw [hs.outgoing_aperture]
  cases hu : x.side with
  | unstable =>
    rw [ite_eq_right (by decide), aperture, s.switch_lo hu, step_path]
    exact ⟨s.c.mem_sockets.mp hx, le_rfl, hs.lo_lt_hi ..⟩
  | stable =>
    rw [ite_eq_left rfl]
    exact (hs.fork_spot hx z).1

lemma socket_side_incoming {l : Tick} (hl : s.Leg l) (he : l.succ = s.aperture x z) :
    x.side = .stable := by
  have := hl.unstable_blocked
  rw [he, hs.socket_aperture, Option.map_some] at this
  cases hu : x.side with
  | stable => rfl
  | unstable => exact (this (congrArg some hu)).elim

lemma socket_side_outgoing (hl : s.Leg (s.aperture x z)) :
    x.side = .unstable := by
  have := hl.stable_blocked
  rw [hs.socket_aperture, Option.map_some] at this
  cases hu : x.side with
  | stable => exact (this (congrArg some hu)).elim
  | unstable => rfl

end Good

variable (s)

/-- Traversal determined by incoming and outgoing legs. Inverse for
composable leg pairs (meeting at a vertex). -/
def turn (k l : Tick) : Tick :=
  if s.socket k.succ = none then l else k.succ

lemma turn_eq (t : Tick) : s.turn (s.incoming t) (s.outgoing t) = t := by
  unfold turn incoming outgoing
  cases e : s.socket t with
  | none => simp [e]
  | some x =>
    cases hu : x.side <;> simp only [Option.map_some, hu, Option.some.injEq] <;> simp [e]

namespace Good

variable {s} (hs : s.Good)
include hs

lemma turn_spec {k l : Tick} (hk : s.Leg k) (hl : s.Leg l)
    (hk' : s.Corner k.succ) (hl' : s.Corner l) (h : s.place k.succ = s.place l) :
    s.Corner (s.turn k l) ∧ s.incoming (s.turn k l) = k ∧ s.outgoing (s.turn k l) = l := by
  rcases hk'.cases with ht | ⟨x, hx, z, e⟩
  · rw [turn, ite_eq_left ht.2]
    refine ⟨hl', ?_, hl.outgoing⟩
    rw [ht.fixed] at h
    rcases hl'.cases with hu | ⟨y, hy, z', rfl⟩
    · rw [hu.incoming, ← hu.fixed, ← h, Tick.pred_succ]
    rw [hs.incoming_aperture, ite_eq_left (hs.socket_side_outgoing hl)]
    rw [hs.place_aperture] at h
    rw [← h, Tick.pred_succ]
  · have hn : s.socket k.succ ≠ none := by rw [e, hs.socket_aperture]; exact nofun
    rw [turn, ite_eq_right hn]
    refine ⟨hk', hk.incoming, ?_⟩
    have hu := hs.socket_side_incoming hk e
    rw [e, hs.place_aperture] at h
    rcases hl'.cases with ht | ⟨y, hy, z', rfl⟩
    · rw [e, hs.outgoing_aperture, ite_eq_left hu, h, ht.fixed]
    rw [hs.place_aperture] at h
    obtain ⟨rfl, _⟩ := hs.fork_inj hx hy h
    rw [hs.socket_side_outgoing hl] at hu
    contradiction

lemma turn_step {k l : Tick} (hk : s.Step k) (hl : s.Step l)
    (h : s.place k.succ = s.place l) :
    s.Corner (s.turn k l) ∧ s.incoming (s.turn k l) = k ∧ s.outgoing (s.turn k l) = l :=
  hs.turn_spec hk.leg hl.leg hk.finish hl.start h

end Good

/-! ## Terminal legs -/

lemma lo_away (g : Gate) (z : ℤ) :
    s.lo (.arm (.away g)) z = s.center (.gate g) z := rfl

lemma hi_into (k : Terminal) (z : ℤ) :
    s.hi (.arm (.into k)) z = s.center (.gate k.gate) z :=
  sub_add_cancel ..

lemma terminal_into (k : Terminal) (z : ℤ) :
    s.terminal (.into k) z = ⟨.path (.arm (.into k)) z, s.hi (.arm (.into k)) z⟩ := by
  rw [hi_into]; rfl

lemma terminal_away (g : Gate) (z : ℤ) :
    s.terminal (.away g) z = ⟨.path (.arm (.away g)) z, s.lo (.arm (.away g)) z⟩ := rfl

lemma gate_into (k : Terminal) (z : ℤ) :
    s.gate (.into k) z = (s.terminal (.into k) z).succ := rfl

lemma gate_away (g : Gate) (z : ℤ) :
    s.gate (.away g) z = (s.terminal (.away g) z).pred := rfl

lemma armLeg_into (k : Terminal) (z : ℤ) :
    s.armLeg (.into k) z = s.terminal (.into k) z := rfl

lemma armLeg_away (g : Gate) (z : ℤ) :
    s.armLeg (.away g) z = s.gate (.away g) z := rfl

lemma succ_armLeg_into (k : Terminal) (z : ℤ) :
    (s.armLeg (.into k) z).succ = s.gate (.into k) z := rfl

lemma succ_armLeg_away (g : Gate) (z : ℤ) :
    (s.armLeg (.away g) z).succ = s.terminal (.away g) z :=
  Tick.succ_pred _

@[simp] lemma terminal_row (a : Arm) (z : ℤ) :
    (s.terminal a z).row = .path (.arm a) z := rfl

lemma terminal_inj {a a' : Arm} {z' : ℤ}
    (h : s.terminal a z = s.terminal a' z') : a = a' ∧ z = z' := by
  have hr := congrArg Tick.row h
  simpa using hr

@[simp] lemma gate_row (a : Arm) (z : ℤ) :
    (s.gate a z).row = .path (.arm a) z := by cases a <;> rfl

lemma gate_inj {a a' : Arm} {z' : ℤ}
    (h : s.gate a z = s.gate a' z') : a = a' ∧ z = z' := by
  have hr := congrArg Tick.row h
  simpa using hr

@[simp] lemma armLeg_row (a : Arm) (z : ℤ) :
    (s.armLeg a z).row = .path (.arm a) z := by cases a <;> rfl

lemma armLeg_inj {a a' : Arm} {z' : ℤ}
    (h : s.armLeg a z = s.armLeg a' z') : a = a' ∧ z = z' := by
  have hr := congrArg Tick.row h
  simpa using hr

lemma not_corner_gate (a : Arm) (z : ℤ) : ¬s.Corner (s.gate a z) := by
  cases a with
  | into =>
    rw [gate_into, terminal_into, Tick.succ_mk, corner_path]
    rintro ⟨-, -, h⟩
    omega
  | away =>
    rw [gate_away, terminal_away, Tick.pred_mk, corner_path]
    rintro ⟨-, h, -⟩
    omega

lemma not_step_armLeg (a : Arm) (z : ℤ) : ¬s.Step (s.armLeg a z) := by
  intro h
  cases a with
  | into k => exact s.not_corner_gate (.into k) z h.finish
  | away g => exact s.not_corner_gate (.away g) z h.start

variable {s} {a : Arm}

private lemma excess_left (hp : p ∈ s.c.cords) (hl : s.left p z ≤ i) (h : i < s.lo p z) :
    ∃ g, Arm.away g ∈ s.c.arms ∧ Tick.mk (.path p z) i = s.gate (.away g) z := by
  unfold left at hl
  split at hl
  next hn =>
    have he : i = s.lo p z - 1 := by omega
    subst i
    cases p with
    | link => contradiction
    | arm a =>
      cases a with
      | into => contradiction
      | away g => exact ⟨g, s.c.arm_mem_cords.mp hp, rfl⟩
  next => exact (h.not_ge hl).elim

private lemma excess_right (hp : p ∈ s.c.cords) (hr : i ≤ s.right p z) (h : s.hi p z < i) :
    ∃ k, Arm.into k ∈ s.c.arms ∧ Tick.mk (.path p z) i = s.gate (.into k) z := by
  unfold right at hr
  split at hr
  next hn =>
    have he : i = s.hi p z + 1 := by omega
    subst i
    cases p with
    | link => contradiction
    | arm a =>
      cases a with
      | away => contradiction
      | into k => exact ⟨k, s.c.arm_mem_cords.mp hp, by rw [gate_into, terminal_into]; rfl⟩
  next => exact (h.not_ge hr).elim

lemma Post.cases (h : s.Post t) :
    s.Corner t ∨ ∃ a ∈ s.c.arms, ∃ z, t = s.gate a z := by
  rcases t with ⟨_ | ⟨p, z⟩, i⟩
  · exact .inl h
  obtain ⟨hp, l, r⟩ := s.post_path.mp h
  rcases lt_or_ge i (s.lo p z) with lo | lo
  · obtain ⟨g, hm, e⟩ := excess_left hp l lo
    exact .inr ⟨_, hm, z, e⟩
  rcases lt_or_ge (s.hi p z) i with hi | hi
  · obtain ⟨k, hm, e⟩ := excess_right hp r hi
    exact .inr ⟨_, hm, z, e⟩
  exact .inl (s.corner_path.mpr ⟨hp, lo, hi⟩)

lemma Leg.cases (h : s.Leg t) :
    s.Step t ∨ ∃ a ∈ s.c.arms, ∃ z, t = s.armLeg a z := by
  rcases t with ⟨_ | ⟨p, z⟩, i⟩
  · exact .inl h
  obtain ⟨hp, l, r⟩ := s.leg_path.mp h
  rcases lt_or_ge i (s.lo p z) with lo | lo
  · obtain ⟨g, hm, e⟩ := excess_left hp l lo
    exact .inr ⟨_, hm, z, e⟩
  rcases lt_or_ge i (s.hi p z) with hi | hi
  · exact .inl (s.step_path.mpr ⟨hp, lo, hi⟩)
  obtain ⟨k, hm, e⟩ := excess_right hp (Int.add_one_le_iff.mpr r) (by omega)
  refine .inr ⟨_, hm, z, ?_⟩
  rw [← Tick.succ_mk, ← succ_armLeg_into] at e
  simpa only [Tick.pred_succ] using congrArg Tick.pred e

namespace Good

variable (hs : s.Good)
include hs

lemma terminal_spot (ha : a ∈ s.c.arms) (z : ℤ) :
    s.Spot (s.terminal a z) := by
  have hp := s.c.arm_mem_cords.mpr ha
  have h := hs.lo_lt_hi (.arm a) z
  cases a with
  | into =>
    rw [terminal_into, Spot, corner_path, socket_path, ite_eq_right h.ne', ite_eq_left rfl]
    exact ⟨⟨hp, h.le, le_rfl⟩, rfl⟩
  | away =>
    rw [terminal_away, Spot, corner_path, socket_path, ite_eq_left rfl]
    exact ⟨⟨hp, le_rfl, h.le⟩, rfl⟩

lemma armLeg_leg (ha : a ∈ s.c.arms) (z : ℤ) :
    s.Leg (s.armLeg a z) := by
  have ht := hs.terminal_spot ha z
  cases a with
  | into =>
    have := hs.outgoing_leg ht.corner
    rw [ht.outgoing] at this
    exact this
  | away =>
    have := hs.incoming_leg ht.corner
    rw [ht.incoming] at this
    exact this

lemma gate_post (ha : a ∈ s.c.arms) (z : ℤ) :
    s.Post (s.gate a z) := by
  have h := hs.armLeg_leg ha z
  cases a with
  | into => exact h.finish
  | away => exact h.start

lemma socket_gate (a : Arm) (z : ℤ) :
    s.socket (s.gate a z) = none := by
  have h := hs.center_even (.gate a.gate) z
  apply hs.socket_of_odd
  cases a with
  | into => exact h.add_one
  | away => exact h.sub_odd odd_one

lemma place_gate (a : Arm) (z : ℤ) :
    s.place (s.gate a z) = s.gate a z :=
  place_of_socket_none (hs.socket_gate ..)

lemma period_terminal (ha : a ∈ s.c.arms) (z : ℤ) :
    s.period (s.terminal a z) = z :=
  hs.period_path (hs.terminal_spot ha z).corner.post

lemma period_gate (ha : a ∈ s.c.arms) (z : ℤ) :
    s.period (s.gate a z) = z := by
  have h := hs.gate_post ha z
  cases a
  · rw [gate_into, terminal_into, Tick.succ_mk] at h ⊢
    exact hs.period_path h
  · rw [gate_away, terminal_away, Tick.pred_mk] at h ⊢
    exact hs.period_path h

lemma period_armLeg (ha : a ∈ s.c.arms) (z : ℤ) :
    s.period (s.armLeg a z) = z := by
  cases a
  · exact hs.period_terminal ha z
  · exact hs.period_gate ha z

end Good
end Score
end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
