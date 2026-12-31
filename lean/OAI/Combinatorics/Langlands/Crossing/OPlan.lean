module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Ordinary two-leg plan

Interface for synchronizing two ordinary junctions.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset Filter Real

namespace OPlan

/-- A summand with two steps.
The two steps are taken in order x,y (x consuming the first label,
y consuming the second), or y,x if `rev` is true.
Each step sums over a slack label. -/
structure Bin (W : Bool → Type*) (u : Bool → ℕ) where
  rev : Bool
  /-- Middle bath dimensions. -/
  m : Bool → ℕ
  m_pos (i : Bool) : 0 < m i
  /-- Number of summands for slack in each step. -/
  k : ℕ
  k_pos : 0 < k
  first : (i : Bool) → Fin k → W i → Matrix (Fin (m i)) (Fin (u i)) ℚ
  second : (i : Bool) → Fin k → W i → Matrix (Fin (u i)) (Fin (m i)) ℚ

variable {W : Bool → Type*} {u : Bool → ℕ}

def Bin.comp (b : Bin W u) (i : Bool) (s t : Fin b.k) (j k : W i) :
    Matrix (Fin (u i)) (Fin (u i)) ℚ :=
  b.second i t (if b.rev then j else k) * b.first i s (if b.rev then k else j)

structure Error (W : Bool → Type*) (u : Bool → ℕ) where
  comp : (i : Bool) → W i → W i → Matrix (Fin (u i)) (Fin (u i)) ℚ


def Error.Small (e : Error W u) (loss : ℝ) : Prop :=
  ∃ (i : Bool) (r : ℕ), 0 < r ∧ log r ≤ log (u i) - loss ∧
    ∀ j k : W i,
      ∃ (A : Matrix (Fin r) (Fin (u i)) ℚ) (B : Matrix (Fin (u i)) (Fin r) ℚ),
        e.comp i j k = B * A

end OPlan

/-- Packed synchronization plan on two ordinary legs.
`W` are the two label sets; `z` is the target total log-size
change (in order x,y, with its negative in y,x). -/
structure OPlan (W : Bool → Type*) [∀ i, DecidableEq (W i)] (n : ℕ) (z ε T C : ℝ) where
  /-- Boundary bath dimensions. -/
  u : Bool → ℕ
  u_pos (i : Bool) : 0 < u i
  bins : ℕ
  bin : Fin bins → OPlan.Bin W u
  errors : ℕ
  err : Fin errors → OPlan.Error W u
  identity (j k : ∀ i, W i) (a d : ∀ i, Fin (u i)) :
    (∏ i, if j i = k i ∧ a i = d i then (1 : ℚ) else 0) =
      (∑ b, ∑ s, ∑ t, ∏ i, (bin b).comp i s t (j i) (k i) (a i) (d i)) +
      ∑ e, ∏ i, (err e).comp i (j i) (k i) (a i) (d i)
  u_le (i : Bool) : log (u i) ≤ C * n ^ 2
  bins_le : bins ≤ C
  slack_le (b : Fin bins) : log (bin b).k ≤ ε * n
  shift_le (b : Fin bins) (i : Bool) : |log ((bin b).m i) - log (u i)| ≤ C * n
  total (b : Fin bins) :
    |(∑ i, (log ((bin b).m i) - log (u i))) - (if (bin b).rev then -z else z)| ≤ C
  errors_le : errors ≤ exp n
  small (e : Fin errors) : (err e).Small (T * n)

/-- Existence of plans uniformly. -/
def OPlanResult : Prop :=
  ∀ L ε T : ℝ, 0 < L → 0 < ε → 0 < T →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (z : ℝ), |z| ≤ L * n →
          ∀ (W : Bool → Type*) [∀ i, DecidableEq (W i)] [∀ i, Fintype (W i)],
            (∀ i, Fintype.card (W i) ≤ exp (L * n)) →
            Nonempty (OPlan W n z ε T C)

end OAI.Combinatorics.Langlands.Crossing
