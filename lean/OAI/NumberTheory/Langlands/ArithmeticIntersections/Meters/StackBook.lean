module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Haze
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent

/-!
# Register repetition counts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter
open scoped Topology

abbrev Counts := ℝ → ℕ → ℕ

variable {rawFog : UFrame ℕ} [RawFree rawFog]

/-- Ambient rounding choice: counts must give the right rates. Use like
`RawFree`, with at most one in scope. -/
class StackBook (c : outParam Counts) : Prop where
  rate (w) (hw : 0 ≤ w) :
    Tendsto (fun s => c w s / (2 * scale s ^ 2)) haze.f (𝓝 w)

/-- Exact rational refinements for the chosen rounding. -/
def CoherentCounts (c : Counts) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ k : ℕ, 0 < k → ∀ᶠ s in haze.f, c (k * w) s = k * c w s

def repetitions {c : Counts} [StackBook c] : Counts := c

lemma scale_factorial (n : ℕ) : scale n = n.factorial := by
  rw [scale, steep, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (Real.log n.factorial / 3)
    = Real.log n.factorial by push_cast; ring,
    Real.exp_log (by exact_mod_cast n.factorial_pos)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
