module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
public import OAI.RingTheory.Dimension.TranscendenceDegree
public import OAI.RingTheory.LogValuation.OrthogonalPMonomials

/-!
# Cartier frames

A `CartierFrame` consists of a p-basis in the coordinate ring and a nonzero
common denominator for its Cartier coefficients. For an increasing pair of
valuations, `CartierFrame.IsAdaptedPair` requires orthogonal expansion in
the upper valuation and equality on the denominator.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A p-basis in the ring, with a nonzero denominator clearing Cartier coefficients. -/
structure CartierFrame (A : Subalgebra k K) where
  coord : Fin (enatTrdeg k K).toNat → K
  denominator : K
  coord_mem : ∀ i, coord i ∈ A
  denominator_mem : denominator ∈ A
  denominator_ne_zero : denominator ≠ 0
  basis : IsPBasis (ringChar k) coord
  isDenominator : CartierFrame.IsDenominator A basis denominator

namespace CartierFrame

variable {A : Subalgebra k K} (F : CartierFrame A)
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Cartier expansion is orthogonal. -/
abbrev Orthogonal (g : LogValuation K Γ) : Prop := g.OrthogonalPMonomials (ringChar k) F.coord

/-- Orthogonality at `g` and agreement of `m` and `g` on the denominator. The condition
`m ≤ g` on `A` is treated separately. -/
structure IsAdaptedPair (m g : LogValuation K Γ) : Prop where
  orthogonal : F.Orthogonal g
  denominator_eq : m F.denominator = g F.denominator

theorem coord_ne_zero [Fact (1 < ringChar k)] (i) : F.coord i ≠ 0 := by
  classical
  intro h
  have hi := F.basis.coeff_self i
  rw [h, F.basis.coeff_zero] at hi
  have hf := congrFun hi (Pi.single i 1)
  rw [Pi.zero_apply, Pi.single_eq_same] at hf
  exact zero_ne_one hf

theorem sq_mul_coeff_mem [Fact (1 < ringChar k)] {f : K} (hf : F.denominator ^ 2 * f ∈ A) (i) :
    F.denominator ^ 2 * F.basis.coeff f i ∈ A :=
  F.isDenominator.sq_mul_coeff_mem F.denominator_mem hf i

theorem mul_mem_of_pow_mem [NeZero (ringChar k)] {f : K} (hf : f ^ ringChar k ∈ A) :
    F.denominator * f ∈ A :=
  F.isDenominator.mul_mem_of_pow_mem hf

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Simultaneous
