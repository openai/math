module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-!
# Recovery of rational cuts

A cut converges on rank metric (as per `Bridge.Cut`) with convergence also
of degrees, and with the limiting cut rational.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A : ∀ i, (R i).Bundle} {B : S.Bundle}

/-- Passing a cut with recovery (finite limiting degree). -/
structure Recover (b : Bridge p A B) (X : ∀ i, (A i).Cut) (Y : B.Cut) : Prop where
  cut : b.Cut X Y
  rat : B.Rational Y
  degree : Tendsto (fun i => (A i).d (X i)) U.f (𝓝 (B.d Y))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
