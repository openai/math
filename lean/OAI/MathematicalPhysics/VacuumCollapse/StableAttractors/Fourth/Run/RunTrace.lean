module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.Node

/-!
# Tracking through a run

Interface shared by analytic propagation and the geometric path argument
(ERun.1). The reach relation for individual steps is separated so this file
doesn't need any installation. Packet/bin indices won't matter for the tracking.
See `Spec`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

@[expose] public section
noncomputable section

open Scan

/-- Transverse to the ruling lines: gap in pose (position and direction). -/
def PoseGap (ls : Set Ruling) (η : ℝ) (v : Node) : Prop :=
  ∀ l ∈ ls, ∀ t ∈ l.times, η ≤ dist v.pt (l.pt t) + dist v.dir (l.dir t)

/-- The geometry allowed for a single propagation step, ordinary or spill.
The step length bound is imposed separately. -/
abbrev Reach := Bool → Node → Node → Prop

/-- Permitted time step. -/
def Sep (d s t : ℝ) : Prop := d/2 ≤ t - s ∧ t - s ≤ 3*d/2

/-- Track the phase node and count steps/spills up to here. -/
structure Point where
  n : ℕ
  l : ℕ
  node : Node
deriving Inhabited

variable [Epoch] [Cur]

structure Input (R : Region) (k : Shape) where
  start : Atom R k
  accept : Node → Prop
  steps : ℕ
  spills : ℕ

variable {R : Region} {k : Shape}

def Atom.node (a : Atom R k) : Node := (a.s, a.z)

namespace Input

variable (I : Input R k)

/-- Not terminal (so we'll take another step here). -/
def Can (p : Point) : Prop :=
  p.n < I.steps ∧ p.l < I.spills ∧ I.accept p.node

variable (d : ℝ) (reach : Reach)

structure Step (p q : Point) : Prop where
  can : I.Can p
  next : q.n = p.n + 1
  sep : Sep d p.node.t q.node.t
  move : ∃ b : Bool, reach b p.node q.node ∧ q.l = p.l + b.toNat

structure Track (n : ℕ) (f : ℕ → Point) : Prop where
  start : f 0 = ⟨0, 0, I.start.node⟩
  step (i : ℕ) : i < n → I.Step d reach (f i) (f (i+1))

def Reaches (p : Point) : Prop :=
  ∃ f, I.Track d reach p.n f ∧ f p.n = p

variable {I d reach} {n : ℕ} {f : ℕ → Point} {p q : Point}

theorem Track.length (h : I.Track d reach n f) {i : ℕ} (hi : i ≤ n) : (f i).n = i := by
  induction i with
  | zero => rw [h.start]
  | succ i ih => rw [(h.step i hi).next, ih (Nat.le_of_succ_le hi)]

theorem Track.reaches (h : I.Track d reach n f) {i : ℕ} (hi : i ≤ n) :
    I.Reaches d reach (f i) := by
  refine ⟨f, ?_⟩
  rw [h.length hi]
  exact ⟨⟨h.start, fun j hj => h.step j (Nat.lt_of_lt_of_le hj hi)⟩, rfl⟩

theorem Reaches.start : I.Reaches d reach ⟨0, 0, I.start.node⟩ :=
  ⟨fun _ => ⟨0, 0, I.start.node⟩, ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩, rfl⟩

theorem Reaches.step (h : I.Reaches d reach p) (s : I.Step d reach p q) :
    I.Reaches d reach q := by
  obtain ⟨f, t, e⟩ := h
  refine ⟨fun i => if i ≤ p.n then f i else q, ?_⟩
  rw [s.next]
  constructor
  · constructor
    · rw [ite_eq_left (Nat.zero_le _), t.start]
    intro i hi
    rw [ite_eq_left (Nat.le_of_lt_succ hi)]
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
    · rw [ite_eq_left (show i+1 ≤ p.n from h)]; exact t.step i h
    · rw [ite_eq_right (Nat.not_succ_le_self _), e]; exact s
  · exact ite_eq_right (Nat.not_succ_le_self _)

theorem Reaches.induction {motive : Point → Prop} (h : I.Reaches d reach p)
    (start : motive ⟨0, 0, I.start.node⟩)
    (step : ∀ x y, I.Reaches d reach x → I.Step d reach x y → motive x → motive y) :
    motive p := by
  obtain ⟨f, t, e⟩ := h
  suffices hh : ∀ i ≤ p.n, motive (f i) from e ▸ hh p.n le_rfl
  intro i hi
  induction i with
  | zero => rw [t.start]; exact start
  | succ i ih =>
    have lo := Nat.le_of_succ_le hi
    exact step _ _ (t.reaches lo) (t.step _ hi) (ih lo)

theorem Reaches.count (h : I.Reaches d reach p) :
    p.n ≤ I.steps ∧ p.l ≤ I.spills ∧ p.l ≤ p.n := by
  apply h.induction
  · exact ⟨Nat.zero_le _, Nat.zero_le _, le_rfl⟩
  intro x y _ s ih
  rcases s.move with ⟨b, -, e⟩
  have l : y.l ≤ x.l + 1 := by
    rw [e]
    cases b
    · exact Nat.le_succ _
    exact le_rfl
  rw [s.next]
  exact ⟨s.can.1, l.trans s.can.2.1, l.trans (Nat.succ_le_succ ih.2.2)⟩

theorem Reaches.elapsed (h : I.Reaches d reach p) :
    p.n * (d/2) ≤ p.node.t - I.start.s ∧
      p.node.t - I.start.s ≤ p.n * (3*d/2) := by
  apply h.induction
  · change (0 : ℕ) * _ ≤ I.start.s - I.start.s ∧
        I.start.s - I.start.s ≤ (0 : ℕ) * _
    rw [Nat.cast_zero, zero_mul, zero_mul, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  intro x y _ s ih
  rw [s.next, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul,
      ← sub_add_sub_cancel y.node.t x.node.t I.start.s,
      add_comm (y.node.t - x.node.t)]
  exact ⟨add_le_add ih.1 s.sep.1, add_le_add ih.2 s.sep.2⟩

end Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
