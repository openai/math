module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Lorentz sequence size

Arrange the values in decreasing order. Weighting the value at rank `n + 1` by
`(n + 1) ^ (1 / 2 - 1 / h)` and taking the `ℓʰ` norm gives the Lorentz size
with exponents `(2, h)`. The case `h = ∞` uses the supremum.

One may also apply the weight to the average of the first `n + 1` values.
This leads to a subadditive size, by submajorization of rearrangements.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace OAI.Analysis.SequenceSpaces.Lorentz

/-- Decreasing rearrangement, rank `n+1`, for a bounded nonnegative sequence.
The `0` padding is immaterial if `ι` is infinite. -/
def decreasingRearrangement {ι : Type*} (b : ι → ℝ) (n : ℕ) : ℝ :=
  sSup {t | t = 0 ∨ (0 ≤ t ∧ ∃ s : Finset ι, n < s.card ∧ ∀ i ∈ s, t ≤ b i)}

/-- Weight at rank `n+1`: incorporates the harmonic-measure factor
`1 / (n + 1)` before taking the `h`-norm. Also works at `∞`. -/
def weight (h : ℝ≥0∞) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) ^ ((1 : ℝ) / 2 - h.toReal⁻¹)

def weighted (h : ℝ≥0∞) (a : ℕ → ℝ) (n : ℕ) : ℝ := weight h n * a n

/-- Written out to avoid a bundled membership requirement in the statement.
Used only on nonnegative sequences with finite norm (`Memℓp` proofs elsewhere). -/
def size (h : ℝ≥0∞) (a : ℕ → ℝ) : ℝ :=
  if h = ∞ then ⨆ n, ‖weighted h a n‖
  else (∑' n, ‖weighted h a n‖ ^ h.toReal) ^ h.toReal⁻¹

def cesaroMean (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), a j) / (n + 1)

end OAI.Analysis.SequenceSpaces.Lorentz

end
