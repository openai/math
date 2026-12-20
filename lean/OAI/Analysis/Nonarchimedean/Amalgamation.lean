module

public import OAI.Analysis.Nonarchimedean.BerkovichSpectrum.SpectralRadius
import OAI.Analysis.Nonarchimedean.Tensor.Seminorm
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Amalgamation of ultrametric field extensions

On the tensor product of two extensions the projective norm agrees with
the field norms on each factor. A point of the Berkovich spectrum yields
a contraction into a normed field. Its restrictions to both factors are
isometries and agree on the base.
-/

namespace OAI.Analysis.Nonarchimedean

open scoped Tensor TensorProduct
open UniformSpace

universe u v w

/-- Two ultrametric field extensions embed isometrically in a common extension. -/
public theorem exists_common_extension (K : Type u) (L : Type v) (M : Type w)
    [NormedField K] [NormedField L] [NormedField M]
    [NormedAlgebra K L] [NormedAlgebra K M]
    [IsUltrametricDist L] [IsUltrametricDist M] :
    ∃ (F : Type (max v w)) (_ : NormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F)
      (_ : NormedAlgebra K F) (_ : NormedAlgebra L F) (_ : NormedAlgebra M F),
      IsScalarTower K L F ∧ IsScalarTower K M F := by
  obtain ⟨E, _, _, g, hg⟩ := BerkovichSpectrum.exists_contractive_hom (L ⊗[K] M)
  let F := Completion E
  let f := (algebraMap E F).comp g
  have hf (x) : ‖f x‖ ≤ ‖x‖ := (norm_algebraMap' _ _).trans_le (hg x)
  let i : L →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeLeft
  let j : M →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeRight
  let := ContractiveHom.toNormedAlgebra ⟨f.comp i.toRingHom,
    fun x ↦ (hf (x ⊗ₜ[K] (1 : M))).trans (by simp [Tensor.norm_tmul])⟩
  let := ContractiveHom.toNormedAlgebra ⟨f.comp j.toRingHom,
    fun x ↦ (hf ((1 : L) ⊗ₜ[K] x)).trans (by simp [Tensor.norm_tmul])⟩
  let := ContractiveHom.toNormedAlgebra ⟨f.comp (algebraMap K _),
    fun x ↦ (hf (algebraMap K _ x)).trans (by simp [Tensor.norm_tmul])⟩
  refine ⟨F, inferInstance, IsUltrametricDist.of_normedAlgebra E, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact IsScalarTower.of_algebraMap_eq fun x ↦ congrArg f (i.commutes x).symm
  · exact IsScalarTower.of_algebraMap_eq fun x ↦ congrArg f (j.commutes x).symm

end OAI.Analysis.Nonarchimedean
