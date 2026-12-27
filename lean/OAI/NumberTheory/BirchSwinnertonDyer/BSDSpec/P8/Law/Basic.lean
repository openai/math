module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open Finset

/-- Probability a uniform symmetric k×k matrix over 𝔽_ℓ is nonsingular. -/
def beta (ℓ k : ℕ) : ℝ :=
  ∏ j ∈ range ((k + 1) / 2), (1 - (ℓ : ℝ)^(-(2 * (j : ℤ) + 1)))

/-- The conditional probability given a linear Frobenius in Sp with
fixed space of dimension d. Zero if d exceeds the rank. -/
def conditional (ℓ r d : ℕ) : ℝ :=
  beta ℓ (r - d) * ∏ j ∈ range d, (1 - (ℓ : ℝ)^((j : ℤ) - r))

def proportion (ℓ g r : ℕ) : ℝ :=
  let h : ℕ := (r + 1) / 2
  beta ℓ r * ∑ a ∈ range (g + 1),
    ((-1 : ℝ)^a * (ℓ : ℝ)^((1 - 2 * (h : ℤ)) * a)) /
    ∏ j ∈ range a, ((ℓ : ℝ)^(2 * (j + 1)) - 1)

/-- The same in dimension one. The denominator is |SL₂(𝔽_ℓ)|. -/
def elliptic (ℓ r : ℕ) : ℝ :=
  let h : ℕ := (r + 1) / 2
  beta ℓ r * (1 - (ℓ : ℝ)^(2 - 2 * (h : ℤ)) / (ℓ * ((ℓ : ℝ)^2 - 1)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
