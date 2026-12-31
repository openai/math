module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Control

/-!
# Star layouts

Use a nonempty sublist of leaf indices, in order. This suffices to state
the order-independent property of Paper 1 recovery: the gate feeds the
center into each leaf, independently of any ordering.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped NNReal

/-- A nonempty selection of leaves from `Fin m`, with nonnegative weights on it.
Construct by skipping the current index, taking the current index only,
or taking it followed by a nonempty selection, scanning indices left to right. -/
inductive Star : ℕ → Type
  | skip {m} : Star m → Star (m+1)
  | one {m} : ℝ≥0 → Star (m+1)
  | cons {m} : ℝ≥0 → Star m → Star (m+1)

namespace Star

variable {I : Type}

def wire (c : Clock I) : ∀ {m}, Star m → PureWire c
  | _, .skip s => wire c s
  | _, .one _ => c.bit
  | _, .cons _ s => c.bit.tensor (wire c s)

def gate (c : Clock I) : ∀ {m} (s : Star m), Control c.bit (s.wire c)
  | _, .skip s => gate c s
  | _, .one _ => Control.add c
  | _, .cons _ s => (Control.add c).both (gate c s)

/-- Weighted sum of per-leaf costs with squared weights. -/
def cost : ∀ {m}, Star m → (Fin m → ℝ) → ℝ
  | _, .skip s, v => cost s (v ∘ Fin.succ)
  | _, .one a, v => (a : ℝ)^2 * v 0
  | _, .cons a s, v => (a : ℝ)^2 * v 0 + cost s (v ∘ Fin.succ)

theorem cost_mono {m} (s : Star m) {v w : Fin m → ℝ} (h : v ≤ w) :
    s.cost v ≤ s.cost w := by
  induction s with
  | skip _ ih => exact ih fun i ↦ h i.succ
  | one _ => exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
  | cons _ _ ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)) (ih fun i ↦ h i.succ)

end Star

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
