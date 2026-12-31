module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
import OAI.NumberTheory.Langlands.CompoundMatrices
import OAI.NumberTheory.Langlands.FRep.MatrixIso
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Compatibility of exterior power with scalar extension
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Module Algebra.TensorProduct

variable {k : Type} [Field k] {G : Type*} [Group G] {l : Type} [Field l]
  (X : FRep k G) (n : ℕ)

variable (l) in
lemma exterior_baseChange [Algebra k l] :
    ((X.baseChange l).exterior n).Iso ((X.exterior n).baseChange l) := by
  let b := Module.finBasis k X
  refine iso_of_toMatrix_eq ((basis l b).exteriorPower n) (basis l (b.exteriorPower n)) ?_
  intro g
  change LinearMap.toMatrix ((basis l b).exteriorPower n) ((basis l b).exteriorPower n)
      (exteriorPower.map n ((X.ρ g).baseChange l)) =
    LinearMap.toMatrix (basis l (b.exteriorPower n)) (basis l (b.exteriorPower n))
      ((exteriorPower.map n (X.ρ g)).baseChange l)
  rw [LinearMap.toMatrix_exteriorPower_map, LinearMap.toMatrix_baseChange,
    LinearMap.toMatrix_baseChange, LinearMap.toMatrix_exteriorPower_map, Matrix.compound_map]

lemma exterior_map (σ : k →+* l) :
    ((X.map σ).exterior n).Iso ((X.exterior n).map σ) :=
  letI := σ.toAlgebra
  X.exterior_baseChange l n

end OAI.NumberTheory.Langlands.FRep
