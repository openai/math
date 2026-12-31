module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Determinant as top exterior power
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open exteriorPower Module

variable {k : Type} [Field k] {G : Type*} [Group G]

lemma exterior_dim (X : FRep k G) : (X.exterior X.dim).Iso (line X.det) := by
  let b : Basis (Fin X.dim) k X := Module.finBasis k X
  let f := alternatingMapLinearEquiv b.det
  have hf (v) : f (ιMulti k X.dim v) = b.det v := alternatingMapLinearEquiv_apply_ιMulti _ _
  have hs : Function.Surjective f := fun x ↦
    ⟨x • ιMulti k X.dim b, by rw [map_smul, hf, b.det_self, smul_eq_mul, mul_one]⟩
  have hi : Function.Injective f := by
    refine (f.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs
    rw [finrank_self, exteriorPower.finrank_eq]
    exact Nat.choose_self _
  refine ⟨.mk (.ofBijective f ⟨hi, hs⟩) ?_⟩
  intro g
  apply exteriorPower.linearMap_ext
  ext v
  change f (exteriorPower.map X.dim (X.ρ g) (ιMulti k X.dim v)) =
    LinearMap.det (X.ρ g) * f (ιMulti k X.dim v)
  rw [map_apply_ιMulti, hf, hf, b.det_comp]

end OAI.NumberTheory.Langlands.FRep
