module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Concentrating bundles
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

/-- A rank-one bundle with constant slope. -/
structure Bundle.Firm {R : Arith} (A : R.Bundle) (x : ℝ) : Prop where
  rank : A.rank = 1
  dAbs : A.dAbs x = 0

/-- Concentration to an optional moving center, with limiting rank one. -/
structure Peaks {I : Type*} {R : Arith} (l : Filter I) (A : I → R.Bundle)
    (x : I → ℝ) : Prop where
  rank : Tendsto (fun i => (A i).rank) l (𝓝 1)
  dAbs : Tendsto (fun i => (A i).dAbs (x i)) l (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
