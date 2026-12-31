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
The proof has been modified. The placeholder has been replaced with a proof
that transports the seven-color theorem along a graph isomorphism.
-/
module

public import OAI.Geometry.PlaneColoring.Main

@[expose] public section

namespace SimpleGraph

/-- The graph on a set of points in the Euclidean plane joining points exactly one unit apart. -/
def UnitDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph V where
  Adj x y := Dist.dist x y = 1
  symm.symm x y := by simp [_root_.dist_comm]

end SimpleGraph

open SimpleGraph (UnitDistancePlaneGraph)
open scoped SimpleGraph

namespace Erdos508

/-- The minimum number of colors needed to distinguish all unit-distance pairs in the plane. -/
noncomputable def planeChromaticNumber : ℕ∞ :=
  SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ)

scoped notation "χ(ℝ²)" => planeChromaticNumber

def HadwigerNelsonProblem.answer : ℕ∞ := 7

/-- The unit-distance graph of the Euclidean plane has chromatic number seven. -/
theorem HadwigerNelsonProblem :
    χ(ℝ²) = HadwigerNelsonProblem.answer := by
  let e : UnitDistancePlaneGraph Set.univ ≃g
      SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1) :=
    { toEquiv := Equiv.Set.univ _
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.fromRel_adj, Equiv.Set.univ_apply, UnitDistancePlaneGraph,
          Subtype.dist_eq, dist_comm y.val x.val, or_self]
        exact and_iff_right_of_imp fun h => dist_ne_zero.mp (by rw [h]; exact one_ne_zero) }
  exact (SimpleGraph.chromaticNumber_congr e).trans
    OAI.Geometry.PlaneColoring.chromaticNumber_unitDistanceGraph

end Erdos508
