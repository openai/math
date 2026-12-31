module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Array-predicate UL interface -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Packet Filter Topology
open scoped ENNReal

variable {R : Arith}

/-- Unnormalized array ranked PP. -/
abbrev rankedArray (A : R.Bundle) : RankPP Mat ℝ where
  toPP := A.arrayPP
  len := A.arrayRank
  strict := A.arrayRank_strict

variable {I : Type} {r : I → Arith}

abbrev ArrayUL (U : UFrame I) (A : (i : I) → (r i).Bundle) (B : R.Bundle) :=
  RankUL U (fun i => (A i).arrayRank) B.rankedArray

/-- Relaxation of bundle heights on the arrays. -/
structure Relaxes {U} {A : (i : I) → (r i).Bundle} {B : R.Bundle} (L : ArrayUL U A B) : Prop where
  le {a} (p : (i : I) → (A i).arrayPP.pred a) {c : ℝ≥0∞} :
    Tendsto (fun i => ((A i).array a).height (p i)) U.f (𝓝 c) →
    (B.array a).height (L.cls p) ≤ c
  recovers {a} (p : B.arrayPP.pred a) :
    ∃ q, L.cls q = p ∧
     Tendsto (fun i => ((A i).array a).height (q i)) U.f (𝓝 ((B.array a).height p))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
