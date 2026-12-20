module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FieldValues
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Weight

/-!
# Formal motions with a piecewise linear cost

A `CappedMotion` has a uniform coefficient cutoff and satisfies the
contraction inequalities on a prescribed set of marks. Its cost depends
piecewise linearly on the valuation.

`CappedMotion.exists_finite_orthogonality_test` says that, for every finite set of marks, finitely many
such motions detect orthogonality. If they all contract at their prescribed
costs, some frame from a fixed finite family is orthogonal.
-/

open OAI.RingTheory

@[expose] public section
noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A candidate letter, equipped with a piecewise linear cost. -/
structure CappedMotion (A : Subalgebra k K) (M : Set K) where
  letter : FormalMotion A
  cost : LogValuation K ValueField → ValueField
  piecewiseLinear : PiecewiseLinear Set.univ (valuationFunctions K) cost
  algebraic : letter.IsAlgebraic
  cutoff : letter.HasCutoff {v | v.Trivial k} id cost Set.univ
  bound : ∀ v : LogValuation K ValueField, v.Trivial k →
    ∀ f ∈ M, ∀ j, letter.weight v (cost v) j f ≤ v f

lemma CappedMotion.cost_map {A : Subalgebra k K} {M} (c : CappedMotion A M)
    (v : LogValuation K ValueField) (g : ValueField →+o ValueField) :
    c.cost (v.map g) = g (c.cost v) :=
  c.piecewiseLinear.valuationFunctions_map ..

end OAI.AlgebraicGeometry.Resolution.Simultaneous
