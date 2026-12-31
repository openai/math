module

public import Mathlib.Data.Nat.Factorial.Basic
public import OAI.NumberTheory.Langlands.LMS.Test.TestScale

/-!
# Input to synchronization at successive scales (P1 prescribed separation)

The comparisons in SP §§4.50/54, in our streamlined setting where each "sample"
is deterministic. `Flow` consists of candidate rays simultaneously in all systems,
with candidate height bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
open Filter LMS

inductive Step where
  | geo : ℕ → Step
  | loc : ℕ → Step

def Step.rate (i : ℕ) : ℝ := ((i + 2).factorial : ℝ)⁻¹

theorem Step.rate_pos (i : ℕ) : 0 < Step.rate i :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))

variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}

/-- Busemann value (convex sign; multiplied by speed). -/
def buse {X : Type*} [MetricSpace X] [Zero X] (x : ℝ → X) (z : X) : ℝ :=
  limUnder atTop fun t => (dist z (x t) ^ 2 - dist 0 (x t) ^ 2) / (2 * t)

variable (S : Step → LMS C)

/-- Uniformly bounded, centered (after subtracting mean) rays.
We ignore behavior at negative arguments. -/
structure Candidate (x : ∀ i, ℝ → S i A) : Prop where
  zero (i) : x i 0 = 0
  ray (i) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (x i t) (x i u) = |t - u| * dist (x i 1) 0
  bounded : ∃ H : ℝ, ∀ i t, 0 ≤ t →
    (shift (0 : S i A) (-(t * H)) ≤ x i t ∧ x i t ≤ shift 0 (t * H))
  centered (i t) (ht : 0 ≤ t) : (S i).Centered (shift (x i t) (-rk (x i t)))

/-- Candidate height quotes and their Busemann budget at finite steps. -/
structure Flow (w : ℝ) where
  pos : 0 < w
  pure (i) : (S (.geo i)).Pure
  cap {A : Row C} : (∀ i, ℝ → S i A) → ℝ → Prop
  candidate {A : Row C} {x} {c} : cap (A := A) x c → Candidate S x
  nonneg {A : Row C} {x} {c} : cap (A := A) x c → 0 ≤ c
  cap_dilate {A : Row C} {x} {c} : cap (A := A) x c → ∀ s > 0,
    cap (fun i t => x i (s * t)) (s * c)
  mul {A B : Row C} {x} {y} {c d} : cap (A := A) x c → cap (A := B) y d →
    cap (fun i t => (S i).mul (x i t) (y i t)) (c + d)
  test {A : Row C} (m : Test A) : cap (fun i => m.path (S i)) 0
  budget {A : Row C} {x} {c} (hx : cap (A := A) x c) (m : Test A) (i : ℕ) :
    let b j := buse (x j) (m.eval (S j))
    b (.loc i) ≤ b (.geo i) ∧
      b (.geo (i + 1)) ≤ b (.loc i) + Step.rate i * (c / w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
