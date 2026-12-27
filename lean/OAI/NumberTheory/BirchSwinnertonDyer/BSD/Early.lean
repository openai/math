module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import Mathlib.Analysis.Normed.Field.Approximation

/-!
# Localization: density and injectivity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Topology Filter Polynomial


lemma mem_range_of_isIntegral {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [IsAlgClosed L] (i : L →ₐ[K] E)
    {x : E} (hx : IsIntegral K x) :
    x ∈ Set.range i :=
  letI := i.toRingHom.toAlgebra
  have : IsScalarTower K L E :=
    .of_algebraMap_eq fun x => (i.commutes x).symm
  hx.mem_range_algebraMap_of_minpoly_splits (K := L) (IsAlgClosed.splits _)

section
variable {K F E L : Type*} [Field K] [NormedField F] [NormedField E]
  [Algebra K F] [Algebra K E] [NormedAlgebra F E] [IsScalarTower K F E]
  [Field L] [Algebra K L] [IsAlgClosed L] [IsAlgClosed E] [Algebra.IsAlgebraic F E]

lemma denseRange_algClosure (hd : DenseRange (algebraMap K F))
    (i : L →ₐ[K] E) : DenseRange i := by
  rw [Metric.denseRange_iff]
  intro x r hr
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let n := (minpoly F x).natDegree
  have hn : 0 < n := minpoly.natDegree_pos hx
  have hm : 0 < max ‖x‖ 1 := by positivity
  have he : 0 < (r / max ‖x‖ 1) ^ n / (n + 1 : ℝ) := by positivity
  obtain ⟨g,hg,hdeg,hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd (minpoly.monic hx) he
  obtain ⟨y,hy,h⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt he (minpoly.aeval F x)
    (minpoly.monic hx) (hg.map _) (by rw [natDegree_map, hdeg]) hc (IsAlgClosed.splits _)
  obtain ⟨y,rfl⟩ := mem_range_of_isIntegral i (x := y)
    ⟨g,hg,(aeval_map_algebraMap F y g).symm.trans (mem_aroots.mp hy).2⟩
  refine ⟨y, ?_⟩
  rw [dist_eq_norm]
  refine h.trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_inv_cancel₀ (by positivity), Real.rpow_one, div_mul_cancel₀ _ hm.ne']

end

open scoped LocalNorm PlaceNorm

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace Place
variable (v : Place K)

lemma denseRange_prolong : DenseRange v.prolong :=
  denseRange_algClosure v.dense _

lemma gal_isometry (σ : GalAbs v.Completion) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm σ (norm_algHom σ.toAlgHom)

lemma loc_injective : Function.Injective v.loc := by
  intro σ τ h
  apply DFunLike.coe_injective
  refine v.denseRange_prolong.equalizer (v.gal_isometry σ).continuous
    (v.gal_isometry τ).continuous (funext fun x => ?_)
  rw [Function.comp_apply, Function.comp_apply, ← v.loc_apply, ← v.loc_apply, h]

lemma isClosedEmbedding_loc : IsClosedEmbedding v.loc :=
  v.loc.continuous.isClosedEmbedding v.loc_injective

lemma isClosed_decomp : IsClosed (v.decomp : Set (GalAbs K)) :=
  v.isClosedEmbedding_loc.isClosed_range

end Place

namespace FPlace
variable (v : FPlace K)

lemma denseRange_prolong : DenseRange v.prolong :=
  (Place.finite v).denseRange_prolong

lemma loc_injective : Function.Injective v.loc :=
  (Place.finite v).loc_injective

lemma isClosedEmbedding_loc : IsClosedEmbedding v.loc :=
  (Place.finite v).isClosedEmbedding_loc

lemma isClosed_decomp : IsClosed (v.decomp : Set (GalAbs K)) :=
  (Place.finite v).isClosed_decomp

end FPlace

namespace IPlace
variable (v : IPlace K)

lemma denseRange_prolong : DenseRange v.prolong :=
  (Place.infinite v).denseRange_prolong

lemma loc_apply (σ : GalAbs v.Completion) (x : AlgebraicClosure K) :
    v.prolong (v.loc σ x) = σ (v.prolong x) :=
  (Place.infinite v).loc_apply σ x

lemma loc_injective : Function.Injective v.loc :=
  (Place.infinite v).loc_injective

lemma isClosedEmbedding_loc : IsClosedEmbedding v.loc :=
  (Place.infinite v).isClosedEmbedding_loc

lemma isClosed_decomp : IsClosed (v.decomp : Set (GalAbs K)) :=
  (Place.infinite v).isClosed_decomp

end IPlace

lemma IPlace.denseRange_complexClosure (v : IPlace K) : DenseRange v.complexClosure :=
  v.toComplex.surjective.denseRange.comp v.denseRange_prolong v.isometry_toComplex.continuous

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
