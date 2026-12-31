module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.RelA
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Criterion for recovering arrows

Given two UI sequences of bundles and relations, this criterion
is equivalent to existence of a recovered graph in any passage.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Topology
open Filter

variable {I : Type} {R : I → Arith}

/-- Domain has negligible corank; vertical ambiguity has negligible rank;
graph degree asymptotic to source degree. -/
structure Liftable (U : UFrame I) (A A' : ∀ i, (R i).Bundle)
    (r : ∀ i, RelA (A i).gen (A' i).gen) : Prop where
  domain : Tendsto (fun i => (R i).rank (r i).dom.quot) U.f (𝓝 0)
  unique : Tendsto (fun i => (R i).rank (r i).mulVal.obj) U.f (𝓝 0)
  degree : Tendsto (fun i => ((A i).bip (A' i)).d (r i).sb - (A i).deg) U.f (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
