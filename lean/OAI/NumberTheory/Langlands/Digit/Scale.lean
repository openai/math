module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Ultrafilter

/-!
# Scale of ordinary digit lattices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open Filter

/-- Ultrafilter and scaling factors. We allow general n tending to infinity to
accommodate subsequences. -/
structure Scale where
  u : Ultrafilter ℕ
  n : ℕ → ℕ
  M : ℕ → ℝ
  tends : Tendsto n (u : Filter ℕ) atTop
  pos : ∀ᶠ i in (u : Filter ℕ), 0 < M i

namespace Scale

variable (s : Scale)

/-- Underlying filter. -/
abbrev l : Filter ℕ := s.u

/-- Finite rate label. -/
def FiniteRate (D : ℕ → Type) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in s.l, Real.log (Nat.card (D i)) ≤ C * (s.n i * s.M i)

/-- Rate. -/
def rate (D : ℕ → Type) : ℝ :=
  limUnder s.l fun i => Real.log (Nat.card (D i)) / (s.n i * s.M i)

end Scale
end OAI.NumberTheory.Langlands.Digit
