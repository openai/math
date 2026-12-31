/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from google-deepmind/formal-conjectures at revision
7c03ccd3839e2bf74d90a25d7d20090a5e538640, using the statement from
FormalConjectures/ErdosProblems/508.lean and the graph definition from
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph.lean.
This file was modified for Comparator. The answer is fixed at seven and the
proof is left as a placeholder for comparison with the solution.
-/
module

public import Mathlib

@[expose] public section

namespace SimpleGraph

/-- The graph on a set of points in the Euclidean plane joining points exactly one unit apart. -/
def UnitDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph V where
  Adj x y := Dist.dist x y = 1
  symm.symm x y := by simp [_root_.dist_comm]

end SimpleGraph

open SimpleGraph (UnitDistancePlaneGraph)

namespace Erdos508

/-- The minimum number of colors needed to distinguish all unit-distance pairs in the plane. -/
noncomputable def planeChromaticNumber : ℕ∞ :=
  SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ)

scoped notation "χ(ℝ²)" => planeChromaticNumber

def HadwigerNelsonProblem.answer : ℕ∞ := 7

/-- The unit-distance graph of the Euclidean plane has chromatic number seven. -/
theorem HadwigerNelsonProblem :
    χ(ℝ²) = HadwigerNelsonProblem.answer := by
  sorry

end Erdos508
