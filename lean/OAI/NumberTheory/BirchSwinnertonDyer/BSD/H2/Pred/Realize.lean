module

public import Mathlib.Topology.Order.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Represent

/-!
# Predicate realization theorem
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe t v u w

namespace BSD.H2.Pred

variable {L : Type u} [Category.{v} L] [Preadditive L]

/-- Predicate realization.

Extend length from the category of pieces to its cokernel completion by
Euler characteristic, then take the Serre quotient by objects of length zero.
For each label, its predicates correspond exactly, in order, to the
subobjects of the image of its top predicate in the quotient. -/
theorem Ranked.realize [Nonempty L]
    {X : L → Type w} [∀ A, PartialOrder (X A)] [∀ A, BoundedOrder (X A)]
    {P : Pred X} {l : ∀ {A}, X A → ℝ}
    (hr : P.Ranked l) (hs : P.Sums) :
    Nonempty (Model.{max u v w} P l) := by
  exact hr.realize_aux hs

theorem Model.complete {X : L → Type w}
    [∀ A, Lattice (X A)] [∀ A, MetricSpace (X A)] [∀ A, CompleteSpace (X A)]
    [∀ A, ContinuousInf (X A)] [∀ A, ContinuousSup (X A)]
    {P : Pred X} {l : ∀ {A}, X A → ℝ}
    (M : P.Model l) (h : ∀ A, Continuous (l (A := A)))
    (hy : ∀ (A : L) {ε : ℝ}, 0 < ε → ∃ δ > 0,
      ∀ x y : X A, x ≤ y → l y - l x < δ → dist x y < ε) :
    Length.Complete M.C := by
  exact M.complete_aux h hy

end BSD.H2.Pred

end OAI.NumberTheory.BirchSwinnertonDyer
