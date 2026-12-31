module

public import OAI.NumberTheory.Langlands.RepeatGate

/-!
## A language for measurements extracting from local metric systems

For use in the high-dimensional construction supporting P9.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- Raw outcomes type.

Given points on `I`-repeated row, indexed by `T`, at a scale `h`,
we look at pairs consisting of point i and point j acted upon by a gate g.
The report includes the displacement gap curve of each such pair (strikes t
in units of h), and its distance. The latter measurement would be redundant
because the gap curve suffices to recover it; we include it to simplify
checking closedness. -/
abbrev Quiz.Report (I T : Type) [Finite I] : Type :=
  T → MatIso I I → T → Option ℝ → ℝ

/-- The quiz specifies a cap on all points and a closed constraint on the
report. We will require, in addition, determinacy conditions. -/
structure Quiz (I T : Type) [Finite I] where
  cap : ℝ
  test : Set (Quiz.Report I T)
  closed : IsClosed test

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]
    {S : LMS C} {A : Row C}

namespace Quiz

variable {I T : Type} [Finite I] [Nonempty I]

def report (h : ℝ) (x : T → S (A.reps I)) : Report I T :=
  fun i g j t => match t with
    | some s => gap (x i) (shift (S.gate g (x j)) (h * s)) / h
    | none   => dist (x i) (S.gate g (x j)) / h

/-- Determinacy from the two-copy identity. -/
def Detect (z : S A) : Prop :=
  dist (S.mul z z) 0 ^ 2 = 2 * dist z 0 ^ 2 + 2 * rk z ^ 2

/-- A win in a given local metric system `S` on a row `A` at scale `h` (intended
positive). Determinacy for these elements will ensure the measurements in
the report survive even under revaluation in a limiting system's world. -/
structure Wins (q : Quiz I T) (h : ℝ) (x : T → S (A.reps I)) : Prop where
  success : report h x ∈ q.test
  lower (i) : shift 0 (-(q.cap * h)) ≤ x i
  upper (i) : x i ≤ shift 0 (q.cap * h)
  detect (i) : Detect (x i)
  detect_sup (i g j t) : Detect (x i ⊔ shift (S.gate g (x j)) (h * t))

end Quiz

structure Parcel where
  I : Type
  T : Type
  [finite : Finite I]
  [nonempty : Nonempty I]
  quiz : Quiz I T

attribute [instance] Parcel.finite Parcel.nonempty

structure Catalog where
  ι : Type
  parcel : ι → Parcel

def Parcel.Won (p : Parcel) (S : LMS C) (A : Row C) (h : ℝ) : Prop :=
  ∃ x : p.T → S (A.reps p.I), p.quiz.Wins h x

def Catalog.Won (k : Catalog) (S : LMS C) : Prop :=
  ∀ i h, 0 < h → ∃ A : Row C, A.dim = 1 ∧ (k.parcel i).Won S A h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
