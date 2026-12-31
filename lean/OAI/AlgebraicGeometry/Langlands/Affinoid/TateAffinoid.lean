module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Defs
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateSplit
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateMap

/-!
# Strict polydiscs are strict affinoid
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

instance : Affinoid K K := by
  let x : Fin 0 → K := Fin.elim0
  let f := eval K x (fun i => Fin.elim0 i)
  exact ⟨0, f, continuous_eval ..,
    fun a => ⟨algebraMap K _ a, f.commutes a⟩⟩

instance (A : Type*) [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] (σ : Type*) [Finite σ] : Affinoid K (TateAlg σ A) := by
  obtain ⟨n,f,hf,hs⟩ := Affinoid.presentation (K := K) (A := A)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin n ⊕ σ)
  exact ⟨m, (map σ f hf).comp (splitHom K e.symm),
    (continuous_map σ f hf).comp (continuous_splitHom K e.symm),
    (map_surjective σ f hf hs).comp (split K e.symm).surjective⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
