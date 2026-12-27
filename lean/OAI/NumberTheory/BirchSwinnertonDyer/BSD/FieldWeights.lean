module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction

/-!
# Absolute local degrees and moduli

Includes the classification of archimedean completions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma FPlace.localDegree_pos (v : FPlace K) : 0 < v.localDegree :=
  Module.finrank_pos

lemma IPlace.localDegree_pos (v : IPlace K) : 0 < v.localDegree :=
  Module.finrank_pos

lemma Place.localDegree_pos (v : Place K) : 0 < v.localDegree := by
  cases v with
  | finite w => exact w.localDegree_pos
  | infinite w => exact w.localDegree_pos

instance (v : FPlace K) : NeZero v.localDegree := ⟨v.localDegree_pos.ne'⟩
instance (v : IPlace K) : NeZero v.localDegree := ⟨v.localDegree_pos.ne'⟩
instance (v : Place K) : NeZero v.localDegree := ⟨v.localDegree_pos.ne'⟩

lemma FPlace.localDegree_rat (v : FPlace ℚ) : v.localDegree = 1 :=
  Module.finrank_self _

lemma IPlace.localDegree_rat (v : IPlace ℚ) : v.localDegree = 1 :=
  Module.finrank_self _

lemma Place.localDegree_rat (v : Place ℚ) : v.localDegree = 1 := by
  cases v with
  | finite w => exact w.localDegree_rat
  | infinite w => exact w.localDegree_rat


namespace IPlace
variable (v : IPlace K)

lemma isometry_complexCompletion : Isometry v.complexCompletion :=
  AddMonoidHomClass.isometry_of_norm _ v.norm_complexCompletion

lemma isReal_iff_complexCompletion :
    v.IsReal ↔ ComplexEmbedding.IsReal v.complexCompletion.toRingHom := by
  rw [isReal_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    change star (v.complexCompletion x) = v.complexCompletion x
    exact congrFun (v.dense.equalizer v.isometry_complexCompletion.continuous.star
      v.isometry_complexCompletion.continuous
      (funext fun y => RingHom.congr_fun h y)) x
  · exact fun h => RingHom.ext fun x => RingHom.congr_fun h _

lemma isReal_iff_bijective :
    v.IsReal ↔ Function.Bijective (algebraMap ℝ v.Completion) := by
  rw [isReal_iff_complexCompletion, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    refine ⟨RingHom.injective _, fun x => ?_⟩
    obtain ⟨y,hy⟩ := Complex.conj_eq_iff_real.mp (RingHom.congr_fun h x)
    exact ⟨y,v.complexCompletion.injective
      ((v.complexCompletion.commutes y).trans hy.symm)⟩
  · intro h
    ext x
    obtain ⟨y,rfl⟩ := h.2 x
    change star (v.complexCompletion _) = v.complexCompletion _
    rw [AlgHom.commutes]
    exact Complex.conj_ofReal _
lemma localDegree_eq_one_iff : v.localDegree = 1 ↔ v.IsReal :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.trans v.isReal_iff_bijective.symm

lemma localDegree_le_two : v.localDegree ≤ 2 := by
  rw [← Complex.finrank_real_complex]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := v.complexCompletion.toLinearMap) v.complexCompletion.injective

lemma localDegree_eq_two_iff : v.localDegree = 2 ↔ ¬v.IsReal := by
  rw [← localDegree_eq_one_iff]
  have := v.localDegree_pos
  have := v.localDegree_le_two
  omega

lemma localDegree_eq_mult : v.localDegree = v.toInfinite.mult := by
  by_cases h : v.IsReal
  · exact (v.localDegree_eq_one_iff.mpr h).trans
      (InfinitePlace.mult_isReal ⟨_,h⟩).symm
  · exact (v.localDegree_eq_two_iff.mpr h).trans
      (InfinitePlace.mult_isComplex ⟨_,InfinitePlace.not_isReal_iff_isComplex.mp h⟩).symm

/-- Identification at a real place. -/
def equivReal (h : v.IsReal) : v.Completion ≃ₐ[ℝ] ℝ :=
  (AlgEquiv.ofBijective (Algebra.ofId _ _) (v.isReal_iff_bijective.mp h)).symm

/-- Identification at a complex place, inducing `v.complexEmbedding`. -/
def equivComplex (h : ¬v.IsReal) : v.Completion ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofBijective v.complexCompletion ⟨v.complexCompletion.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := v.complexCompletion.toLinearMap)
      ((v.localDegree_eq_two_iff.mpr h).trans Complex.finrank_real_complex.symm)).mp
        v.complexCompletion.injective⟩

lemma equivReal_symm_apply (h : v.IsReal) (x : ℝ) :
    (v.equivReal h).symm x = algebraMap _ _ x := rfl

lemma ofReal_equivReal (h : v.IsReal) (x : v.Completion) :
    (v.equivReal h x : ℂ) = v.complexCompletion x := by
  obtain ⟨x,rfl⟩ := (v.equivReal h).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, equivReal_symm_apply, AlgHom.commutes]
  rfl

lemma equivComplex_apply (h : ¬v.IsReal) (x : v.Completion) :
    v.equivComplex h x = v.complexCompletion x := rfl

lemma isometry_equivReal (h : v.IsReal) : Isometry (v.equivReal h) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => by
    rw [← Complex.norm_real, ofReal_equivReal, norm_complexCompletion])

lemma isometry_equivComplex (h : ¬v.IsReal) : Isometry (v.equivComplex h) :=
  v.isometry_complexCompletion

lemma localDegree_smul {k : Type} [Field k] [Algebra k K] (σ : Gal(K/k)) :
    (σ • v).localDegree = v.localDegree := by
  have H : (σ • v).IsReal ↔ v.IsReal := by
    rw [IsReal, IsReal, toInfinite_smul]
    exact InfinitePlace.isReal_smul_iff
  by_cases h : v.IsReal
  · rw [(localDegree_eq_one_iff _).mpr (H.mpr h), (localDegree_eq_one_iff _).mpr h]
  · rw [(localDegree_eq_two_iff _).mpr (H.not.mpr h), (localDegree_eq_two_iff _).mpr h]

end IPlace

namespace Place
variable (v : Place K)

lemma modulus_nonneg (x : v.Completion) : 0 ≤ v.modulus x :=
  pow_nonneg (norm_nonneg _) _

lemma modulus_pos {x : v.Completion} (hx : x ≠ 0) : 0 < v.modulus x :=
  pow_pos (norm_pos_iff.mpr hx) _

lemma modulus_zero : v.modulus 0 = 0 := by
  rw [modulus, norm_zero, zero_pow v.localDegree_pos.ne']

lemma modulus_one : v.modulus 1 = 1 := by
  rw [modulus, norm_one, one_pow]

lemma modulus_mul (x y : v.Completion) :
    v.modulus (x * y) = v.modulus x * v.modulus y := by
  rw [modulus, norm_mul, mul_pow]
  rfl

/-- Normalized modulus as a multiplicative map. -/
def modulusHom : v.Completion →*₀ ℝ where
  toFun := v.modulus
  map_zero' := v.modulus_zero
  map_one' := v.modulus_one
  map_mul' := v.modulus_mul

lemma modulus_inv (x : v.Completion) :
    v.modulus x⁻¹ = (v.modulus x)⁻¹ :=
  map_inv₀ v.modulusHom x

lemma modulus_div (x y : v.Completion) :
    v.modulus (x / y) = v.modulus x / v.modulus y :=
  map_div₀ v.modulusHom x y

lemma modulus_pow (x : v.Completion) (n : ℕ) :
    v.modulus (x ^ n) = v.modulus x ^ n :=
  map_pow v.modulusHom x n

lemma modulus_zpow (x : v.Completion) (n : ℤ) :
    v.modulus (x ^ n) = v.modulus x ^ n :=
  map_zpow₀ v.modulusHom x n

lemma continuous_modulus : Continuous v.modulus :=
  continuous_norm.pow _

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
