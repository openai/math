module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Control

/-!
# Strong solution tests (Nd–f)

Solve cycles, then paths, by two blocks of outward tests.

This file is scalar and non-asymptotic. To fill in the path tests
we need the `Reply`: socket data from the cycles, log frequency
corrections, and gate tests. Here we isolate the existence argument:
what properties need to be checked for the Reply? What do we obtain
on a closed set of winners?

* `Strings.perform`: reap a set on which all the tests pass.
* `Strings.Done`: the resulting exact solution. Paths match, including
  at the apertures; each corner is sharp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Strong

open Code Hb Set Filter
open scoped Topology FastInstances

structure Reply where
  socket : Socket → Phase
  adjust : Cord → ℝ
  place : Gate → V 3
  turn : Arm → V 2

namespace Strings

variable (X : Strings)

/-- Shared position for matching a socket to an aperture.
Use the incoming or outgoing cut as appropriate. -/
def mark (x : Socket) : Pos := match x.side with
  | .unstable => X.note (X.s.aperture x 0)
  | .stable => X.after (X.s.aperture x 0)

@[simp] theorem mark_snd (x : Socket) :
    (X.mark x).2 = (X.note (X.s.aperture x 0)).2 := by
  unfold mark
  cases x.side <;> rfl

variable (r : Reply)

/-- Gap discrepancy. -/
def offsetSocket (x : Socket) : ℝ :=
  (r.socket x).1.1 - (X.mark x).1

structure Answers (J : ℝ) : Prop where
  screen {x} : x ∈ X.s.c.sockets → (r.socket x).1.2 = (X.mark x).2
  socket {x : Socket} : x ∈ X.s.c.sockets → ‖(r.socket x).2‖ ≤ X.ε ^ 100
  gap {x} : x ∈ X.s.c.sockets → Out (X.gap x) (X.offsetSocket r x)
  adjust {p} : p ∈ X.s.c.cords → |r.adjust p| ≤ J
  place {g} : g ∈ X.s.c.gates → ∀ i, Out ((Key.place g i).read X.d) (r.place g i)
  turn {a} : a ∈ X.s.c.arms → ∀ i, Out ((Key.turn a i).read X.d) (r.turn a i)

/-- Dummy data before socket states have been found. -/
def dummy : Reply :=
  ⟨fun x => (X.mark x, 0), 0, 0, 0⟩

theorem dummy_answers {J : ℝ} (he : 0 < X.ε) (hJ : 0 ≤ J) : X.Answers X.dummy J := by
  constructor
  · intros; rfl
  · intros; change ‖(0 : V 2)‖ ≤ _; rw [norm_zero]; positivity
  · intro x _ _; simp [offsetSocket, dummy]
  · intro p _; simpa [dummy]
  · intro g _ i _; simp [dummy]
  · intro a _ i _; simp [dummy]

/-- At an aperture, use the socket on the `side` edge. -/
def tap (s : End) (t : Tick) (p : Phase) : Phase :=
  match X.s.socket t with
  | some x => if x.side = s then r.socket x else p
  | none => p

def arrival (t : Tick) : Phase :=
  X.tap r .unstable t (X.right (X.s.incoming t))

def departure (t : Tick) : Phase :=
  X.tap r .stable t (X.left (X.s.outgoing t))

def force (t : Tick) : Pad :=
  X.test t (X.arrival r t).2 (X.departure r t).2

def fold (x : Socket) : Pad :=
  X.force r (X.s.aperture x 0)

/-- Test values, with auxiliary data. -/
def chart : Key → ℝ
  | .pin => 0
  | .shim t => X.offset t
  | .tip t i => (X.force r t).1 i
  | .sync (.cy j) => X.total (.cy j)
  | .sync (.path p z) => X.total (.path p z) + r.adjust p
  | .wing x => (X.fold r x).2.1
  | .knob x => (X.fold r x).2.2.1
  | .tilt x => (X.fold r x).2.2.2
  | .gap x => X.offsetSocket r x
  | .place g i => r.place g i
  | .turn a i => r.turn a i

/-- Success of first stage. -/
def Ready : Prop :=
  ∀ k ∈ Key.firstStage X.s, X.chart X.dummy k = 0

/-- Exact solution. -/
structure Done : Prop where
  cycles {j} : j ∈ X.s.c.nodes → X.InTune j
  offsets {t} : X.s.Leg t → X.offset t = 0
  sockets {x} : x ∈ X.s.c.sockets → (r.socket x).1 = X.mark x
  arrival {t} : X.s.Corner t → (X.arrival r t).1 = X.note t
  departure {t} : X.s.Corner t → (X.departure r t).1 = X.after t
  join {t} : X.s.Corner t → Join (X.T t) (X.arrival r t) (X.departure r t)
  sharp {t} : X.s.Corner t → X.Sharp t
  total {p} : p ∈ X.s.c.cords → X.total (.path p 0) + r.adjust p = 0
  place {g} : g ∈ X.s.c.gates → r.place g = 0
  turn {a} : a ∈ X.s.c.arms → r.turn a = 0

/-! ## Test properties -/

variable {X r} {t : Tick} {x : Socket}

theorem tap_cases (ht : X.s.Corner t) (s : End) :
    X.tap r s t = id ∨
    ∃ x ∈ X.s.c.sockets, X.tap r s t = fun _ => r.socket x := by
  unfold tap
  cases hx : X.s.socket t
  · left; rfl
  case some x =>
    by_cases hs : x.side = s
    · right; exact ⟨x, ht.post.socket_mem hx, by funext p; exact ite_eq_left hs⟩
    left; funext p; exact ite_eq_right hs

theorem arrival_spot (ht : X.s.Spot t) : X.arrival r t = X.right t.pred := by
  rw [arrival, tap, ht.incoming, ht.2]

theorem departure_spot (ht : X.s.Spot t) : X.departure r t = X.left t := by
  rw [departure, tap, ht.outgoing, ht.2]

theorem arrival_cy (X : Strings) (j : Node) (i : ℤ) :
    X.arrival r (cy j i) = X.right (cy j (i-1)) := by
  rw [arrival, tap, cy, X.s.incoming_cy]; rfl

theorem departure_cy (X : Strings) (j : Node) (i : ℤ) :
    X.departure r (cy j i) = X.left (cy j i) := by
  rw [departure, tap, cy, X.s.outgoing_cy]; rfl

theorem force_cy (X : Strings) (j : Node) (i : ℤ) :
    X.force r (cy j i) =
      X.test (cy j i) (X.right (cy j (i-1))).2 (X.left (cy j i)).2 := by
  rw [force, X.arrival_cy, X.departure_cy]

theorem early_eq (X : Strings) {k : Key} (h : k.Early) :
    X.chart r k = X.chart X.dummy k := by
  cases k with
  | shim => rfl
  | tip t _ =>
    rcases t with ⟨_ | _, _⟩
    · rw [chart, chart, X.force_cy, X.force_cy]
    · exact h.elim
  | sync r =>
    cases r
    · rfl
    · exact h.elim
  | _ => exact h.elim

namespace Good
variable (h : X.Good)
include h

theorem force_shift (z : ℤ) (ht : X.s.Corner t) :
    X.force r (X.s.shift z t) = X.force r t := by
  unfold force arrival departure tap
  rw [h.test_shift z ht.post, Score.socket_shift, Score.incoming_shift, Score.outgoing_shift,
    h.right_shift z (h.score.incoming_leg ht), h.left_shift z (h.score.outgoing_leg ht)]

theorem force_aperture (hx : x ∈ X.s.c.sockets) (z : ℤ) :
    X.force r (X.s.aperture x z) = X.fold r x := by
  rw [← zero_add z, Score.aperture_add, h.force_shift _ (h.score.aperture_corner hx 0)]
  rfl

theorem arrival_aperture (x : Socket) (z : ℤ) :
    X.arrival r (X.s.aperture x z) =
      if x.side = .unstable then r.socket x else X.right (X.s.aperture x z).pred := by
  rw [arrival, tap, h.score.socket_aperture, h.score.incoming_aperture]
  dsimp only
  cases x.side <;> rfl

theorem departure_aperture (x : Socket) (z : ℤ) :
    X.departure r (X.s.aperture x z) =
      if x.side = .stable then r.socket x else X.left (X.s.aperture x z) := by
  rw [departure, tap, h.score.socket_aperture, h.score.outgoing_aperture]
  dsimp only
  cases x.side <;> rfl

theorem note_aperture_mark (z : ℤ) (hs : x.side = .unstable) :
    X.note (X.s.aperture x z) = X.mark x := by
  rw [← zero_add z, Score.aperture_add, h.note_shift, mark, hs]

theorem after_aperture_mark (hx : x ∈ X.s.c.sockets) (z : ℤ) (hs : x.side = .stable) :
    X.after (X.s.aperture x z) = X.mark x := by
  rw [← zero_add z, Score.aperture_add,
    h.after_shift _ (h.score.aperture_corner hx _).post, mark, hs]

theorem offsets_correct
    (ho : ∀ t, X.s.Leg t → X.offset t = 0)
    (hx : ∀ x ∈ X.s.c.sockets, (r.socket x).1 = X.mark x)
    (ht : X.s.Corner t) :
    (X.arrival r t).1 = X.note t ∧ (X.departure r t).1 = X.after t := by
  have hprev (e : X.s.incoming t = t.pred) : (X.right t.pred).1 = X.note t := by
    have hi := h.score.incoming_leg ht
    rw [e] at hi
    rw [X.right_pos (ho _ hi), Tick.succ_pred]
  rcases ht.cases with he | ⟨x, he, z, rfl⟩
  · rw [arrival_spot he, departure_spot he]
    exact ⟨hprev he.incoming, X.left_pos _⟩
  rw [h.arrival_aperture, h.departure_aperture]
  constructor
  · split
    · rename_i hs
      rw [h.note_aperture_mark z hs, hx _ he]
    rename_i hs
    apply hprev
    rw [h.score.incoming_aperture, ite_eq_right hs]
  · split
    · rename_i hs
      rw [h.after_aperture_mark he z hs, hx _ he]
    exact X.left_pos _

theorem offset_zero (ht : X.s.Leg t)
    (h0 : X.chart r (.shim (X.s.rep t)) = 0) :
    X.offset t = 0 := by
  rwa [chart, Score.rep, h.offset_shift _ ht] at h0

theorem force_first (ht : X.s.Corner t)
    (h0 : ∀ i, X.chart r (.tip (X.s.rep t) i) = 0) :
    (X.force r t).1 = 0 := by
  funext i
  have hz := h0 i
  rwa [chart, Score.rep, h.force_shift _ ht] at hz

end Good

variable {B J : ℝ}

namespace Answers
variable (hr : X.Answers r J) (h : X.Control B J)
include hr

theorem tap_small (ht : X.s.Corner t) (s : End) {p : Phase} (hp : ‖p.2‖ ≤ X.ε ^ 100) :
    ‖(X.tap r s t p).2‖ ≤ X.ε ^ 100 := by
  rcases tap_cases (r := r) ht s with he | ⟨x, hx, he⟩
  · rw [he]; exact hp
  rw [he]; exact hr.socket hx

include h

theorem arrival_small (ht : X.s.Corner t) : ‖(X.arrival r t).2‖ ≤ X.ε ^ 100 :=
  hr.tap_small ht _ (h.right_small (h.score.incoming_leg ht))

theorem departure_small (ht : X.s.Corner t) : ‖(X.departure r t).2‖ ≤ X.ε ^ 100 :=
  hr.tap_small ht _ (h.left_small (h.score.outgoing_leg ht))

theorem force_signs (ht : X.s.Corner t) : X.Signs t (X.force r t) :=
  h.signs ht (hr.arrival_small h ht) (hr.departure_small h ht)

theorem fold_signs (hx : x ∈ X.s.c.sockets) :
    Out (X.wing x) (X.fold r x).2.1 ∧ Out (X.knob x) (X.fold r x).2.2.1 ∧
      Out (X.tilt x) (X.fold r x).2.2.2 :=
  (hr.force_signs h (h.score.aperture_corner hx 0)).socket (h.score.socket_aperture ..)

theorem out (k : Key) (hk : k.Active X.s) : Out (k.read X.d) (X.chart r k) := by
  rcases k with _ | t | ⟨t,i⟩ | (j | ⟨p,z⟩) | x | x | x | x | ⟨g,i⟩ | ⟨a,i⟩
  · exact hk.elim
  · obtain ⟨ht, he⟩ := h.score.mem_legs.mp hk
    have := h.shim ht
    rw [shim, h.score.rep_of_here he] at this; exact this
  · obtain ⟨ht, he⟩ := h.score.mem_corners.mp hk
    have := (hr.force_signs h ht).tip i
    rw [tip, h.score.rep_of_here he] at this; exact this
  · have : Row.cy j ∈ X.s.rows := hk
    have := h.total this (c := 0) (by simpa using h.budget)
    rw [add_zero] at this; exact this
  · exact h.total hk (hr.adjust (X.s.path_mem_rows.mp hk).1)
  · exact (hr.fold_signs h hk).1
  · exact (hr.fold_signs h hk).2.1
  · exact hr.gap hk
  · exact (hr.fold_signs h hk).2.2
  · exact hr.place hk _
  · exact hr.turn hk _

end Answers

/-! ## Consequences of passing -/

theorem force_zero_spot (ht : X.s.Spot t) (he : (X.force r t).1 = 0) :
    X.force r t = 0 := by
  refine Prod.ext he ?_
  rw [force, X.test_spot ht]; rfl

theorem Ready.inTune (hd : X.Ready) (h : X.Good) {j} (hj : j ∈ X.s.c.nodes) : X.InTune j := by
  have hop (i : ℤ) : X.offset (cy j i) = 0 :=
    h.offset_zero hj (hd _ ⟨h.score.rep_mem_legs.mpr hj, trivial⟩)
  refine ⟨hop, fun i => ?_, hd (.sync (.cy j)) ⟨X.s.cy_mem_rows.mpr hj, trivial⟩⟩
  have hi : X.s.Spot (cy j i) := ⟨hj, rfl⟩
  have hf : X.force X.dummy (cy j i) = 0 :=
    force_zero_spot hi (h.force_first hi.corner
      (fun _ => hd _ ⟨h.score.rep_mem_corners.mpr hi.corner, trivial⟩))
  rw [X.force_cy] at hf
  exact h.stitch_test hi (hop (i-1)) hf

theorem finish (h : X.Control B J) (hr : X.Answers r J) (hd : X.Ready)
    (hs : ∀ k ∈ Key.secondStage X.s, X.chart r k = 0) : X.Done r := by
  have hz (k : Key) (hk : k.Active X.s) : X.chart r k = 0 := by
    by_cases he : k.Early
    · exact (X.early_eq he).trans (hd k ⟨hk, he⟩)
    · exact hs k ⟨hk, he⟩
  have ho (t : Tick) (ht : X.s.Leg t) : X.offset t = 0 :=
    h.offset_zero ht (hz _ (h.score.rep_mem_legs.mpr ht))
  have hm (x : Socket) (hx : x ∈ X.s.c.sockets) : (r.socket x).1 = X.mark x :=
    Prod.ext (sub_eq_zero.mp (hz (.gap x) hx)) (hr.screen hx)
  have hf {t : Tick} (ht : X.s.Corner t) : X.force r t = 0 := by
    have he := h.force_first ht (fun _ => hz _ (h.score.rep_mem_corners.mpr ht))
    rcases ht.cases with hi | ⟨x,hx,z,rfl⟩
    · exact force_zero_spot hi he
    refine Prod.ext he ?_
    rw [h.force_aperture hx z]
    exact Prod.ext (hz (.wing x) hx) (Prod.ext (hz (.knob x) hx) (hz (.tilt x) hx))
  exact
    { cycles := hd.inTune h.toGood
      offsets := ho _
      sockets := hm _
      arrival := fun ht => (h.offsets_correct ho hm ht).1
      departure := fun ht => (h.offsets_correct ho hm ht).2
      join := fun ht => h.join_test (h.offsets_correct ho hm ht).1
        (h.offsets_correct ho hm ht).2 (hf ht)
      sharp := fun ht => h.sharp_of_test
        (hr.arrival_small h ht) (hr.departure_small h ht) (hf ht)
      total := fun {p} hp => hz (.sync (.path p 0)) (X.s.path_mem_rows.mpr ⟨hp, rfl⟩)
      place := fun hg => funext fun i => hz (.place _ i) hg
      turn := fun ha => funext fun i => hz (.turn _ i) ha }

/-! ## Continuity -/

structure ReplyTends {ι : Type*} (X : Strings) (l : Filter ι) (ri : ι → Reply) (r : Reply) :
    Prop where
  socket {x : Socket} : x ∈ X.s.c.sockets → Tendsto (fun i => (ri i).socket x) l (𝓝 (r.socket x))
  adjust {p} : p ∈ X.s.c.cords → Tendsto (fun i => (ri i).adjust p) l (𝓝 (r.adjust p))
  place {g} : g ∈ X.s.c.gates → Tendsto (fun i => (ri i).place g) l (𝓝 (r.place g))
  turn {a} : a ∈ X.s.c.arms → Tendsto (fun i => (ri i).turn a) l (𝓝 (r.turn a))

namespace Tends
variable {ι : Type*} {l : Filter ι} {Y : ι → Strings} {ri : ι → Reply}
  (h : Tends B l Y X) (hr : X.ReplyTends l ri r)
include h

theorem mark (hx : x ∈ X.s.c.sockets) :
    Tendsto (fun i => (Y i).mark x) l (𝓝 (X.mark x)) := by
  simp only [Strings.mark, h.s]
  cases x.side
  · exact h.after (h.clean.score.aperture_corner hx 0).post
  · exact h.note _

theorem dummy : X.ReplyTends l (fun i => (Y i).dummy) X.dummy :=
  ⟨fun hx => (h.mark hx).prodMk_nhds tendsto_const_nhds,
   fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds⟩

include hr

theorem tap (ht : X.s.Corner t) (s : End) {pi : ι → Phase} {p : Phase}
    (hp : Tendsto pi l (𝓝 p)) :
    Tendsto (fun i => (Y i).tap (ri i) s t (pi i)) l (𝓝 (X.tap r s t p)) := by
  simp only [Strings.tap, h.s]
  cases hx : X.s.socket t
  · exact hp
  dsimp only
  split
  · exact hr.socket (ht.post.socket_mem hx)
  · exact hp

theorem force (ht : X.s.Corner t) :
    Tendsto (fun i => (Y i).force (ri i) t) l (𝓝 (X.force r t)) := by
  simp only [Strings.force, arrival, departure, h.s]
  exact h.test ht.post
    (h.tap hr ht _ (h.right (h.clean.score.incoming_leg ht))).snd_nhds
    (h.tap hr ht _ (h.left (h.clean.score.outgoing_leg ht))).snd_nhds

theorem fold (hx : x ∈ X.s.c.sockets) :
    Tendsto (fun i => (Y i).fold (ri i) x) l (𝓝 (X.fold r x)) := by
  simp only [Strings.fold, h.s]
  exact h.force hr (h.clean.score.aperture_corner hx _)

theorem chart (k : Key) (hk : k.Active X.s) :
    Tendsto (fun i => (Y i).chart (ri i) k) l (𝓝 (X.chart r k)) := by
  rcases k with _ | t | ⟨t,i⟩ | (j | ⟨p,z⟩) | x | x | x | x | ⟨g,i⟩ | ⟨a,i⟩
  · exact hk.elim
  · exact h.offset (h.clean.score.mem_legs.mp hk).1
  · exact tendsto_pi_nhds.mp (h.force hr (h.clean.score.mem_corners.mp hk).1).fst_nhds i
  · exact h.total_cy (X.s.cy_mem_rows.mp hk)
  · have hp := (X.s.path_mem_rows.mp hk).1
    exact (h.total_path hp z).add (hr.adjust hp)
  · exact (h.fold hr hk).snd_nhds.fst_nhds
  · exact (h.fold hr hk).snd_nhds.snd_nhds.fst_nhds
  · exact (hr.socket hk).fst_nhds.fst_nhds.sub (h.mark hk).fst_nhds
  · exact (h.fold hr hk).snd_nhds.snd_nhds.snd_nhds
  · exact tendsto_pi_nhds.mp (hr.place hk) i
  · exact tendsto_pi_nhds.mp (hr.turn hk) i

end Tends

/-! ## Two-stage solution -/

/-- Intermediate set (cycles solved). -/
def round (T : Set Desk) (Y : Desk → Strings) : Set Desk :=
  {x ∈ T | (Y x).Ready}

theorem perform {T : Set Desk} {Y : Desk → Strings} {R : Desk → Reply}
    (s : Score) (hs : ∀ x, (Y x).s = s)
    (hy : ∀ x ∈ T, (Y x).Control B J)
    (ht : ∀ x ∈ T, Tends B (𝓝[T] x) Y (Y x))
    (ha : ∀ x ∈ round T Y, (Y x).Answers (R x) J)
    (hr : ∀ x ∈ round T Y, (Y x).ReplyTends (𝓝[round T Y] x) R (R x)) :
    ∃ W, Reap T (fun x => (Y x).d) W ∧ W ⊆ round T Y ∧ ∀ x ∈ W, (Y x).Done (R x) := by
  let σ x := (Y x).d
  let c x := (Y x).chart (Y x).dummy
  have hc : Tests T σ (Key.firstStage s) c := by
    refine ⟨Key.finite_firstStage _, fun h => h.2, ?_, ?_⟩
    · intro k hk x hx
      exact (ht x hx).chart (ht x hx).dummy k (by rw [hs]; exact hk.1)
    · intro x hx k hk
      exact ((Y x).dummy_answers (hy x hx).ε_pos (hy x hx).budget).out (hy x hx)
        k (by rw [hs]; exact hk.1)
  have hp : pass T (Key.firstStage s) c = round T Y := by
    simp only [pass, round, Ready, hs, c]
  let d x := (Y x).chart (R x)
  have hd : Tests (pass T (Key.firstStage s) c) σ (Key.secondStage s) d := by
    rw [hp]
    refine ⟨Key.finite_secondStage _, fun h => h.1, ?_, ?_⟩
    · intro k hk x hx
      have hu : round T Y ⊆ T := fun _ h => h.1
      exact ((ht x hx.1).mono (nhdsWithin_mono x hu)).chart (hr x hx) k
        (by rw [hs]; exact hk.1)
    · intro x hx k hk
      exact (ha x hx).out (hy x hx.1) k (by rw [hs]; exact hk.1)
  have hw := hc.reap hd (Key.stages_disjoint _)
  rw [hp] at hw
  refine ⟨_, hw, fun _ h => h.1, ?_⟩
  intro x hx
  exact finish (hy x hx.1.1) (ha x hx.1) hx.1.2 (by rw [hs]; exact hx.2)

end Strings
end Strong
end

section
namespace Score

open Code Hb Strong

variable (s : Score)

/-- Cycle leg incident at an aperture, in the direction of its socket. -/
def neckIndex (x : Socket) (z : ℤ) : ℤ := match x.side with
  | .stable => s.switch x z
  | .unstable => s.switch x z - 1

def neck (x : Socket) (z : ℤ) : Tick := cy (x.bridge s.c) (s.neckIndex x z)

theorem neck_add (x : Socket) (z d : ℤ) :
    s.neck x (z + d) = s.shift d (s.neck x z) := by
  refine Tick.ext rfl ?_
  change s.neckIndex x (z + d) = s.neckIndex x z + d * s.N
  unfold neckIndex
  rw [s.switch_add]
  cases x.side
  · rfl
  · exact add_sub_right_comm ..

variable {s} {x : Socket}

theorem neck_stable (hs : x.side = .stable) (z : ℤ) : s.neck x z = s.fork x z := by
  rw [neck, neckIndex, hs]; rfl

theorem neck_unstable (hs : x.side = .unstable) (z : ℤ) :
    s.neck x z = (s.fork x z).pred := by
  rw [neck, neckIndex, hs]; rfl

namespace Good
variable (h : s.Good)
include h

theorem incoming_neck (hs : x.side = .unstable) (z : ℤ) :
    s.incoming (s.aperture x z) = s.neck x z := by
  rw [h.incoming_aperture, ite_eq_left hs, neck_unstable hs]

theorem outgoing_neck (hs : x.side = .stable) (z : ℤ) :
    s.outgoing (s.aperture x z) = s.neck x z := by
  rw [h.outgoing_aperture, ite_eq_left hs, neck_stable hs]

theorem neck_leg (hx : x ∈ s.c.sockets) (z : ℤ) : s.Leg (s.neck x z) :=
  (h.fork_spot hx z).1

theorem neck_here (hx : x ∈ s.c.sockets) : s.Here (s.neck x 0) := by
  have hb := h.center_bounds (Cord.bar_valid (s.c.mem_sockets.mp hx)) 0
  rw [zero_mul] at hb
  have hp := h.post_bounds (h.aperture_corner hx 0).post
  have := h.length
  change 0 ≤ s.neckIndex x 0 ∧ s.neckIndex x 0 < s.N
  unfold neckIndex
  cases x.side <;> dsimp only <;> omega

end Good
end Score
end

namespace Strong.Strings

open Code Hb Filter
open scoped Topology FastInstances

variable {X : Strings} {t : Tick} {r : Reply}

theorem arrival_leg (ht : X.s.Leg t) : X.arrival r t.succ = X.right t := by
  rw [arrival, ht.incoming, tap]
  cases hx : X.s.socket t.succ
  · rfl
  have := ht.unstable_blocked
  rw [hx, Option.map_some] at this
  exact ite_eq_right (fun e => this (congrArg some e))

theorem departure_leg (ht : X.s.Leg t) : X.departure r t = X.left t := by
  rw [departure, ht.outgoing, tap]
  cases hx : X.s.socket t
  · rfl
  have := ht.stable_blocked
  rw [hx, Option.map_some] at this
  exact ite_eq_right (fun e => this (congrArg some e))

/-- Socket arguments to the bank. -/
def pick (X : Strings) (x : Socket) : Pos :=
  (X.key x.side, (X.mark x).2)

variable {x : Socket}

theorem Good.mark_small (h : X.Good) (x : Socket) : ‖(X.mark x).2‖ < X.k.R / 2 := by
  rw [mark_snd]
  exact lt_of_le_of_lt (le_max_right _ _) (h.note_bound _)

theorem Good.pick_mem (h : X.Good) (x : Socket) : X.patch ∈ 𝓝 (X.pick x) :=
  patch_mem (h.key_small x.side) ((h.mark_small x).trans (half_lt_self h.R_pos))

theorem Tends.pick {ι : Type*} {l : Filter ι} {Y : ι → Strings} {B : ℝ}
    (h : Tends B l Y X) (hx : x ∈ X.s.c.sockets) :
    Tendsto (fun i => (Y i).pick x) l (𝓝 (X.pick x)) := by
  simp only [Strings.pick, key, height, h.k, h.ε]
  exact tendsto_const_nhds.prodMk_nhds (h.mark hx).snd_nhds

/-- Reference longitudinal position on the neck (of the periodic cycle). -/
def lipBase (X : Strings) (x : Socket) : ℝ :=
  let t := X.s.neck x 0
  (X.port x.side t (X.chord t)).1.1

/-- Placement of socket for the gap and itinerary tests. -/
def NearLip (X : Strings) (x : Socket) (w : ℝ) : Prop :=
  |w - X.lipBase x - X.key x.side| ≤ X.height / 10

theorem Good.lipBase_eq (h : X.Good) (hx : x ∈ X.s.c.sockets) (z : ℤ) :
    (X.port x.side (X.s.neck x z) (X.chord (X.s.neck x z))).1.1 = X.lipBase x := by
  have hl := h.score.neck_leg hx 0
  rw [← zero_add z]
  rw [Score.neck_add, h.chord_shift _ hl, port.eq_def, h.echo_E hl]; rfl

theorem nearLip_dock (h : X.Good) (x : Socket) {Y : Spindle} {K κ : ℝ}
    (hy : Y.Good X (x.bridge X.s.c) K κ) :
    X.NearLip x
      (Y.dock X (x.bridge X.s.c) x.side (X.s.neckIndex x 0) (X.pick x)).1.1 :=
  (hy.bounds _ _ (mem_of_mem_nhds (h.pick_mem x))).lift rfl

namespace Control

variable {B J : ℝ} (h : X.Control B J)
include h

theorem height_small : X.height ≤ X.k.σ / 10 :=
  (mul_le_of_le_one_left h.ε_pos.le h.seed.h_lt.le).trans h.small

theorem lipBase_close (hx : x ∈ X.s.c.sockets) (hi : X.InTune (x.bridge X.s.c)) :
    |X.lipBase x - X.k.σ * X.gap x| ≤ X.k.σ / 10 := by
  have he : (X.note (X.s.fork x 0)).1 = _ :=
    congrArg Prod.fst (h.note_fork hx 0)
  change _ = X.k.σ * X.gap x at he
  rw [← he]
  unfold lipBase
  cases hs : x.side
  · rw [Score.neck_stable hs]
    exact h.shift (h.score.fork_spot hx 0).corner
  · rw [Score.neck_unstable hs]
    let t := (X.s.fork x 0).pred
    have ht : X.offset t = 0 := hi.offset _
    change |(X.right t).1.1 - _| ≤ _
    rw [X.right_pos ht, show t.succ = _ from Tick.succ_pred _, sub_self, abs_zero]
    exact div_nonneg h.seed.σ_pos.le (by norm_num)

theorem mark_close (hx : x ∈ X.s.c.sockets) : |(X.mark x).1| ≤ 4 * X.k.σ / 10 := by
  have he : |(X.note (X.s.aperture x 0)).1| ≤ X.k.σ / 4 := by
    rw [h.note_aperture hx 0]
    change |X.k.τ * X.wing x| ≤ _
    rw [abs_mul, abs_of_pos h.seed.τ_pos]
    exact (mul_le_of_le_one_right h.seed.τ_pos.le (Key.bound _ h.dial)).trans
      h.seed.τ_small.le
  have := abs_le.mp he
  have := abs_le.mp (h.shift (h.score.aperture_corner hx 0))
  unfold mark
  cases x.side <;> dsimp only <;> rw [abs_le] <;> constructor <;> linarith

theorem gap_out (hx : x ∈ X.s.c.sockets) (hi : X.InTune (x.bridge X.s.c)) {w : ℝ}
    (hw : X.NearLip x w) : Out (X.gap x) (w - (X.mark x).1) := by
  obtain ⟨a, b⟩ := abs_le.mp (h.mark_close hx)
  obtain ⟨c, d⟩ := abs_le.mp (h.lipBase_close hx hi)
  obtain ⟨e, f⟩ := abs_le.mp hw
  obtain ⟨g, k⟩ := abs_le.mp (h.key_abs x.side).le
  have := h.height_small
  intro hgap
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hgap with hz | hz <;>
    rw [hz] at c d ⊢ <;> linarith

/-- Once Tests pass, *any* ray switching through an aperture must
approximately use the same socket position; thus it is on the required lip
for the itinerary test. -/
theorem aperture_lip (hd : X.Done r)
    (hx : x ∈ X.s.c.sockets) (hne : X.NearLip x (r.socket x).1.1)
    (z : ℤ) {t : Tick} (ht : t = X.s.aperture x z)
    {q p : Ends} (hq : X.Fits B (X.s.incoming t) q)
    (hp : X.Fits B (X.s.outgoing t) p) (hj : X.Stitch t q p) :
    (x.side = .unstable → X.Lip .unstable (X.s.incoming t) q) ∧
    (x.side = .stable → X.Lip .stable (X.s.outgoing t) p) := by
  have aux (u : Ends)
      (hclose : dist (X.port x.side (X.s.neck x z) u).1 (X.mark x) ≤ X.height / 10) :
      X.Lip x.side (X.s.neck x z) u := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at hclose
    constructor
    · rw [lift, h.lipBase_eq hx]
      rw [hd.sockets hx] at hne
      have := abs_le.mp hclose.1
      have := abs_le.mp hne
      rw [abs_le]; constructor <;> linarith
    · have he (s : End) : outer s u = (X.port s (X.s.neck x z) u).1.2 := by cases s <;> rfl
      rw [he]
      rw [← dist_zero_right]; apply (dist_triangle _ (X.mark x).2 _).trans
      rw [dist_zero_right]
      linarith [h.mark_small x, h.seed.R_big, h.height_small,
        h.seed.ordinary, norm_nonneg X.k.ordinary, hclose.2]
  subst t
  have hc := h.score.aperture_corner hx z
  obtain ⟨hi,ho⟩ := h.aperture hc (h.score.socket_aperture ..) (hd.sharp hc)
    (max_le hq.2 ((norm_snd_le q).trans hq.1)) (h.still_of_stitch hc hq.1 hp.1 hj)
  rw [hj.pos] at ho
  constructor
  · intro hs
    rw [h.score.incoming_neck hs] at hi ⊢
    rw [← hs]; apply aux
    rw [hs, ← h.note_aperture_mark z hs]
    exact hi
  · intro hs
    rw [h.score.outgoing_neck hs] at ho ⊢
    rw [← hs]; apply aux
    rw [hs, ← h.after_aperture_mark hx z hs]
    exact ho

end Control
end Strong.Strings

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
