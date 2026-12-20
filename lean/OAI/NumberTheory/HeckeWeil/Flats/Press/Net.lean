module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Lane
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

/-- Bundled finite type for indexing. -/
structure Alphabet where
  ty : Type
  [fin : Fintype ty]

attribute [instance] Alphabet.fin

instance : CoeSort Alphabet Type := ⟨Alphabet.ty⟩

/-- Bundle an index type. -/
abbrev alphabet (α : Type) [Fintype α] : Alphabet := ⟨α⟩

/-- Signed direction at a position: `false` outgoing. -/
@[oom_inline] abbrev Port (D : Type) := D × Bool

/-- Opposite port. -/
def rev {D : Type} (p : Port D) : Port D := (p.1, !p.2)

@[simp] theorem rev_rev {D : Type} (p : Port D) : rev (rev p) = p := by simp [rev]

/-- Raw public graph. Image base plus **left** translation of lane.
 Type parameter order directions, bases, lanes. -/
structure Frame (D B X : Type) where
  dart : B → Port D → B × X

/-- Graph plus cable widths in bits (marked on both ends). -/
structure Fabric (D B X : Type) where
  graph : Frame D B X
  w : B × X → Port D → ℕ

variable {D B X Y : Type}

namespace Frame

variable (g : Frame D B X) [AddCommGroup X]

/-- Position at far end of cable. -/
def send (p : Port D) (z : B × X) : B × X :=
  ((g.dart z.1 p).1, (g.dart z.1 p).2 + z.2)

/-- Opposite ports lead back. -/
def Good : Prop := ∀ p z, g.send (rev p) (g.send p z) = z

/-- Follow ports in order. -/
def walk : List (Port D) → B × X → B × X
  | [] => id
  | p :: ps => walk ps ∘ g.send p

end Frame

/-- Potential coefficients. -/
structure Weight where
  a : ℝ
  b : ℝ
  a_ge : 1 ≤ a
  b_nn : 0 ≤ b

namespace Fabric

variable (f : Fabric D B X)

/-- Consistency of marked cable ends. -/
def Good [AddCommGroup X] : Prop :=
  f.graph.Good ∧ ∀ z p, f.w z p = f.w (f.graph.send p z) (rev p)

variable [Fintype D] [Fintype B] [Fintype X]

/-- Total width at position (count both ends on loops). -/
def load (z : B × X) := ∑ p, f.w z p

/-- Total internal cable width. -/
def W : ℕ := ∑ z, ∑ d, f.w z (d, false)

/-- Total width on port over lanes. -/
def total (b : B) (p : Port D) : ℕ := ∑ x, f.w (b, x) p

/-- Mean width on port over lanes. -/
def mean (b : B) (p : Port D) : ℝ := f.total b p / Fintype.card X

/-- Positive load somewhere on the base. -/
def live (b : B) := 0 < ∑ p, f.total b p

/-- Position count over live bases. -/
def n : ℕ := #{b | f.live b} * Fintype.card X

/-- Global flag rounding up the mean live load. -/
def level : ℕ := (∑ b, ∑ p, f.total b p) / f.n + 1

/-- Sum of squared loads. -/
def energy : ℝ := ∑ z, (f.load z : ℝ) ^ 2

/-- Load-spread term: √n times ℓ² norm of loads (by Cauchy would dominate the load sum). -/
def V : ℝ := Real.sqrt (f.n * f.energy)

/-- Potential for contraction estimates. -/
def potential (w : Weight) : ℝ := w.a * f.W + w.b * f.V

/-- Role 0 (none): total load; others components. -/
def vol (z : B × X) : Option (Port D) → ℕ
  | none => f.load z
  | some p => f.w z p

/-- Volume per lane on average (for forecasting). -/
def rate (b : B) : Option (Port D) → ℝ
  | none => ∑ p, f.mean b p
  | some p => f.mean b p

variable {k : ℕ} (s : Fabric D B (Y × Vec k)) [Fintype Y]

/-- Error in forecasting packet volume by base mean. -/
def err (b : B) (p : Option (Port D)) (u : ℕ) (y : Y) (r : Vec k) : ℝ :=
  ∑ i ∈ packet u r, ((s.vol (b, y, i) p : ℝ) - s.rate b p)

/-- Total squared packet error. -/
def loss : ℝ :=
  ∑ b, ∑ p, ∑ u ∈ range (k + 1), ∑ y, ∑ r ∈ heads k u, (s.err b p u y r) ^ 2

/-- Mixer target: total forecast square error controlled by energy. -/
def Mixed : Prop := s.loss ≤ 8 * (k + 1) * s.energy

end Fabric

end OAI.NumberTheory.HeckeWeil.Flats.Press
