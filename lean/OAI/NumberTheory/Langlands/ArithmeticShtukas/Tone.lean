module

public import OAI.NumberTheory.Langlands.Cyc.Disk
public import OAI.NumberTheory.Langlands.BLine.Box.Test

/-! Scalar probe chamber properties. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Cyc BLine
variable {p : ℕ} [Fact p.Prime]

/-- Approximate continuity at duration d by disk contact a sufficiently
large multiple of d. -/
def HoldsTone (f : K p → ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ ⦃z y : K p⦄, Good z → Good y →
      ∀ ⦃t : ℝ⦄, 0 < t → Contact (C*t) z y → f z t - f y t ≤ (e + ε)*t

structure Tone (f : K p → ℝ → ℝ) (e : ℝ) : Prop where
  fee : 0 ≤ e
  hold : HoldsTone f e
  linear : ∃ C : ℝ, ∀ ⦃z : K p⦄, Good z → ∀ ⦃t⦄, 0 < t → |f z t| ≤ C*t
  chamber (b : Box (K p)) : b.set ⊆ punct p →
    ∀ w, HarmOn b.set w → (∀ x ∈ b.set, 0 < extend w x) →
      ∀ T : b.Test, f T.center (w T.center) ≤
        T.source (fun z => f z (w z)) + e * w T.center

end OAI.NumberTheory.Langlands.ArithmeticShtukas
