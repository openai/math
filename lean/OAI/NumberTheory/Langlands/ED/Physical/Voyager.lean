module

public import OAI.NumberTheory.Langlands.ED.Physical

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

/-- A quaternionic test family with Gaussian normalization.
-/
structure Voyager (s : Scalar R) (t : Tests R) : Prop where
  test : ∀ q, Test s (t q)
  cycles : Cycles s (bank t)
  norm (q : Labels) : dxy (axis true) (axis false) (t q).rk 0 = q.val.z

end OAI.NumberTheory.Langlands.ED.Physical
