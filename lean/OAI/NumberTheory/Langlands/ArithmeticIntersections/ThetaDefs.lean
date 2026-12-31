module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Positive theta kernel

P1, scalar:xi.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Real

/-- Riemann's entire function `(1/2) s(s-1) Γℝ(s) ζ(s)`, using a formula with
removable values filled in. -/
def xi (s : ℂ) : ℂ :=
  (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

/-- Positive function obtained by differentiating the theta series. We use the
resulting series as definition. -/
def thetaB (x : ℝ) : ℝ :=
  ∑' n : ℕ, let u := π * ((n : ℝ) + 1)^2 * exp (2 * x)
    exp (x / 2) * (4 * u^2 - 6 * u) * exp (-u)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
