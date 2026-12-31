module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
public import Mathlib.Topology.Algebra.Ring.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.CompoundMatrices

/-!
# Continuity on exterior powers
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
  {G : Type*} [Group G] [TopologicalSpace G]

lemma IsContinuous.exterior {X : FRep k G} (h : X.IsContinuous) (n : ℕ) :
    (X.exterior n).IsContinuous := by
  let b := Module.finBasis k X
  rw [isContinuous_iff_matrix (X := X.exterior n) (b.exteriorPower n)]
  change Continuous (fun g ↦ LinearMap.toMatrix (b.exteriorPower n) (b.exteriorPower n)
    (exteriorPower.map n (X.ρ g)))
  simp only [LinearMap.toMatrix_exteriorPower_map]
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.compound_apply]
  exact ((h.matrix b).matrix_submatrix _ _).matrix_det

end OAI.NumberTheory.Langlands.FRep
