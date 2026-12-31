module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Grid.Band
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Round

/-!
# Tape interpolation criterion

Prices of rounds can be bounded using families of recovery tapes.
A tape runs from each register column, representing an interpolation
at center and remote entries indexed by register rows. Only the value
at that one center needs to be recovered, so a different code grid can
be used for every column. Decoding weights incorporate the column port.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

abbrev Seat {s : Scale} (i : s.ι) := Fin (s.K i)

/-- Packet positions for one fixed center column. -/
abbrev Cell (J : Type) {s : Scale} (i : s.ι) := Option (J × Seat i)

def paint {J V : Type} {i : s.ι} (a : V) (b : J → Seat i → V) : Cell J i → V
  | none => a
  | some (j, l) => b j l

structure Code (p : ℕ) [Fact p.Prime] (s : Scale) where
  J : Type
  [finite : Fintype J]
  grid : ∀ {i : s.ι}, Seat i → Grid (QpBar p) (Cell J i)
  route : ∀ {i : s.ι}, Seat i → Seat i → J → Seat i → QpBar p

attribute [instance] Code.finite

namespace Code

variable (c : Code p s)

/-- Decodes through frequency D within log-cost H, normalized in frame f. -/
structure Reads (f : Frame s) (D : ℕ) (H : ℝ) : Prop where
  correct {i : s.ι} (h k : Seat i) {x} : x ∈ (c.grid k).band (D * s.K i) →
    (if h = k then x none else 0) = ∑ j, ∑ l, c.route h k j l * x (some (j, l))
  cost : ∀ᶠ i in s.U, ∀ (h k : Seat i) j l, Grade (c.route h k j l) (-H * f.k i)
  fixed : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ (h k : Seat i) j l, c.route h k j l ∈ E

variable {c} {D : ℕ} {H : ℝ}

lemma Reads.lift (r : c.Reads f D H) {V : Type} [AddCommGroup V] [Module (QpBar p) V]
    {i : s.ι} (h k : Seat i) {x} (hx : (c.grid k).Band (D * s.K i) x) :
    (if h = k then x none else 0 : V) = ∑ j, ∑ l, c.route h k j l • x (some (j, l)) := by
  induction hx with
  | gen hx v =>
    simp only [← mul_smul, ← Finset.sum_smul, ← r.correct h k hx, ite_smul, zero_smul]
  | add _ _ a b =>
    simp only [smul_add, Finset.sum_add_distrib, ← a, ← b]
    split <;> simp

end Code

abbrev Face (p : ℕ) [Fact p.Prime] (X : Space s) := Mat X X (QpBar p)

/-- Precomposition at each remote position. -/
abbrev Pads (c : Code p s) (X : Space s) :=
  ∀ (i : s.ι), Seat i → c.J → Seat i → Matrix (X.basis i) (X.basis i) (QpBar p)

/-- Pads realize the frame at the center by low-frequency sampling. -/
structure Pads.Work {c : Code p s} {X : Space s} (π : Pads c X) (D : ℕ)
    (M : Face p X) (N : c.J → Face p X) : Prop where
  fixed : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ k j l y x, π i k j l y x ∈ E
  cost : ∀ ε > (0 : ℝ), ∀ᶠ i in s.U, ∀ k j l y x, Grade (π i k j l y x) (-ε * s.K i)
  band : ∀ᶠ i in s.U, ∀ (k : Seat i) y x,
    paint (M i y x) (fun j l => (N j i * π i k j l) y x) ∈ (c.grid k).band (D * s.K i)

namespace Round

variable (a : Round I R)

/-- The payload. A stamp polynomial is sent at each remote letter, to be
used in the reconstruction deck after coupling with the frame pads. -/
structure Tape (c : Code p s) where
  offer : c.J → a.Offer
  pad : a.T → Pads c a.Y.wire.space
  stamp : ∀ (i : s.ι), Seat i → c.J → Seat i → a.g.Flag → a.T →
    Matrix (a.g.slots.wire.space.basis i) (a.g.slots.wire.space.basis i) (Poly p a.cap.Var)

variable {a} {c : Code p s}

namespace Tape

variable (t : a.Tape c)

def goal (P : ℝ) (j : c.J) (b : a.g.Flag) (u : a.T) :=
  a.g.score b + (t.offer j).delta (P - (t.offer j).rate) u

def track (i : s.ι) (k : Seat i) (b : a.g.Flag) (u : a.T) (y x) :=
  paint (a.cap.plug a.z (a.g.val b i y x))
    (fun j l => a.cap.plug (t.offer j).z (t.stamp i k j l b u y x))

structure Works (D : ℕ) (P : ℝ) : Prop where
  offer (j) : (t.offer j).Valid
  pads (u) : (t.pad u).Work D (a.stock u) (fun j => (t.offer j).stock u)
  fixed : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ k j l b u y x, Defined E (t.stamp i k j l b u y x)
  degree : ∃ d : ℕ, ∀ᶠ i in s.U, ∀ k j l b u y x, (t.stamp i k j l b u y x).totalDegree ≤ d * s.K i
  cost : ∀ᶠ i in s.U, ∀ k j l b u y x,
    Gauss a.cap.weight (t.stamp i k j l b u y x) (t.goal P j b u * f.k i)
  track : ∀ᶠ i in s.U, ∀ (k : Seat i) b u y x,
    (c.grid k).Band (D * s.K i) (t.track i k b u y x)

end Tape

variable (a)

/-- Recoverable even upon taking powers. -/
def Streams (P : ℝ) : Prop :=
  ∃ H : ℝ, ∃ D : ℕ, ∀ n : ℕ, 0 < n →
    ∃ (d : ℕ) (c : Code p s) (t : a.Tape c),
      Nat.card c.J ≤ D * n ∧ c.Reads f (2 * (n * d)) H ∧ t.Works d P

end Round

class Amplifier : Prop where
  bound
      {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
      {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
      {I : Incarnation s C (QpBar p)}
      {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}
      {a : Round I R} {P : ℝ} :
    Tuned I R → a.Licensed → a.Streams P → a.probe.price ≤ P

namespace Pads

variable {c : Code p s} {X Y : Space s}
  {M : Face p X} {M' : Face p Y} {N : c.J → Face p X} {N' : c.J → Face p Y}
  {D D' : ℕ} {π : Pads c X} {π' : Pads c Y}

lemma Work.mono (h : π.Work D M N) (l : D ≤ D') : π.Work D' M N :=
  { h with band := h.band.mono fun _ b _ _ _ => (c.grid _).mono (Nat.mul_le_mul_right _ l) (b ..) }

def pair (π : Pads c X) (π' : Pads c Y) : Pads c (X.tensor Y) :=
  fun i k j l => Matrix.of fun y x => π i k j l y.1 x.1 * π' i k j l y.2 x.2

lemma Work.pair (h : π.Work D M N) (g : π'.Work D' M' N') :
    (π.pair π').Work (D + D') (M.tensor M') (fun j => (N j).tensor (N' j)) where
  fixed := by
    filter_upwards [h.fixed, g.fixed] with E m n
    filter_upwards [m, n] with i m n
    exact fun _ _ _ _ _ => E.mul_mem (m ..) (n ..)
  cost := by
    intro ε he
    filter_upwards [h.cost _ (half_pos he), g.cost _ (half_pos he)] with i m n k j l y x
    rw [Pads.pair, Matrix.of_apply]
    exact ((m ..).mul (n ..)).mono (le_of_eq (by ring))
  band := by
    filter_upwards [h.band, g.band] with i m n k y x
    rw [add_mul]
    convert (c.grid k).mul (m k y.1 x.1) (n k y.2 x.2) using 1
    funext a
    rcases a with _ | ⟨j, l⟩
    · rfl
    simp only [paint, Matrix.mul_apply, Mat.tensor_apply, Pads.pair, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

end Pads

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
