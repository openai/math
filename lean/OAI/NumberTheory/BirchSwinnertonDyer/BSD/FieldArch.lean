module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Archimedean embeddings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField
namespace BSD

namespace IPlace
variable {K : Type} [Field K] [NumberField K] [Places K] (v : IPlace K)


/-- A choice of real algebra isomorphism to ℂ. Composition with the
prolongation specifies a complex embedding at each infinite place. -/
def toComplex : AlgebraicClosure v.Completion ≃ₐ[ℝ] ℂ :=
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equivOfAlgebraic ℝ v.Completion _ _

def complexClosure : AlgebraicClosure K →ₐ[ℚ] ℂ :=
  (v.toComplex.toAlgHom.restrictScalars ℚ).comp (v.prolong.restrictScalars ℚ)

/-- The complex embedding of the completion induced by `toComplex`. -/
def complexCompletion : v.Completion →ₐ[ℝ] ℂ :=
  v.toComplex.toAlgHom.comp (IsScalarTower.toAlgHom ℝ v.Completion _)

/-- A choice of embedding into ℂ. -/
def complexEmbedding : K →+* ℂ :=
  v.complexCompletion.toRingHom.comp (algebraMap K v.Completion)

lemma complexClosure_apply (x : AlgebraicClosure K) :
    v.complexClosure x = v.toComplex (v.prolong x) := rfl

lemma complexClosure_algebraMap (x : K) :
    v.complexClosure (algebraMap _ _ x) = v.complexEmbedding x := by
  rw [complexClosure_apply, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K v.Completion (AlgebraicClosure v.Completion)]
  rfl

end IPlace

lemma norm_algHom_of_finite {k F L : Type*}
    [NontriviallyNormedField k] [CompleteSpace k]
    [NormedField F] [NormedField L]
    [NormedAlgebra k F] [NormedAlgebra k L] [FiniteDimensional k F]
    (f : F →ₐ[k] L) (x : F) : ‖f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h (y : F) (hy : y ≠ 0) : ‖f y‖ ≤ ‖y‖ := by
    let g := f.toLinearMap.toContinuousLinearMap
    by_contra! H
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖g‖ ((one_lt_div (norm_pos_iff.mpr hy)).mpr H)
    rw [div_pow, lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hy) n), ← norm_pow,
      ← norm_pow, ← map_pow] at hn
    exact hn.not_ge (g.le_opNorm _)
  apply le_antisymm (h x hx)
  have h' := h x⁻¹ (inv_ne_zero hx)
  rwa [map_inv₀, norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero f).mpr hx))
    (norm_pos_iff.mpr hx)] at h'

namespace IPlace
variable {K : Type} [Field K] [NumberField K] [Places K] (v : IPlace K)

lemma norm_complexCompletion (x : v.Completion) :
    ‖v.complexCompletion x‖ = ‖x‖ :=
  norm_algHom_of_finite _ _

lemma norm_complexEmbedding (x : K) :
    ‖v.complexEmbedding x‖ = v.toInfinite x :=
  (v.norm_complexCompletion _).trans (v.norm_eq _)

end IPlace

def qbarComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := ratInf.complexClosure

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
