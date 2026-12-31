module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Passing flags through bridges
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  [∀ i, Coherent (R i)] [Coherent S]
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

/-- Convergence along a bridge, tested on dense levels. -/
def HasScore (b : Bridge p A B) (f : ∀ i, Score (A i).Cut) (F : Score B.Cut) : Prop :=
  Dense {t | b.Cut (fun i => (f i).ge t) (F.ge t)}

/-- Strong representative: convergence plus convergence of second moments. -/
structure Rep (b : Bridge p A B) (f : ∀ i, Score2 (A i).Cut) (F : Score2 B.Cut) : Prop where
  hasScore : b.HasScore (fun i => f i) F
  moment : Tendsto (fun i => (f i).pair (f i)) U.f (𝓝 (F.pair F))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
