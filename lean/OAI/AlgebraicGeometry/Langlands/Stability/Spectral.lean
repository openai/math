module

public import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Trace.Basic

/-! Values, trace bounds and Galois overfields. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

section
variable (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [NormedField L] [NormedAlgebra F L] [FiniteDimensional F L]

lemma pow_value (x : L) : ∃ c : F, ‖x‖ ^ finrank F L = ‖c‖ := by
  have h := NormedAlgebra.norm_eq_spectralNorm F x
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div] at h
  have hx : IsIntegral F x := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have hp := minpoly.natDegree_pos hx
  rw [Real.eq_rpow_inv (norm_nonneg _) (norm_nonneg _) (by positivity), Real.rpow_natCast] at h
  refine ⟨(minpoly F x).coeff 0 ^ finrank F⟮x⟯ L, ?_⟩
  rw [norm_pow, ← finrank_mul_finrank F F⟮x⟯ L, pow_mul, adjoin.finrank hx, h]

private lemma norm_trace (x : L) : ‖Algebra.trace F L x‖ ≤ ‖x‖ := by
  by_cases h : Algebra.IsSeparable F L
  · let M := AlgebraicClosure F
    let := spectralNorm.normedField F M
    let := spectralNorm.normedAlgebra F M
    have : IsUltrametricDist M :=
      .isUltrametricDist_of_isNonarchimedean_norm (isNonarchimedean_spectralNorm (K := F))
    rw [← norm_algebraMap' M, trace_eq_sum_embeddings]
    apply nsum_le (norm_nonneg x)
    intro σ _
    rw [NormedAlgebra.norm_eq_spectralNorm F (σ x), NormedAlgebra.norm_eq_spectralNorm F x]
    unfold spectralNorm
    rw [minpoly.algHom_eq σ σ.injective]
  · simp [Algebra.trace_eq_zero_of_not_isSeparable h]

lemma norm_nat_unit (K : Type) [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (h : (d : K) ≠ 0) : ‖(d : K)‖ = 1 := by
  have e : ‖(d : K)‖ ^ 1 = ‖(d : K)‖ ^ p := by
    rw [pow_one, ← norm_pow, ← frobenius_def, map_natCast]
  by_contra hn
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rcases lt_or_gt_of_ne hn with a|a
  · exact (pow_right_strictAnti₀ (norm_pos_iff.mpr h) a hp).ne e.symm
  · exact (pow_right_strictMono₀ a hp).ne e

lemma coprime_cartesian (p : ℕ) [Fact p.Prime] [CharP F p] (h : ¬ p ∣ finrank F L) :
    Cartesian F L := by
  have hn : (finrank F L : F) ≠ 0 := (CharP.cast_eq_zero_iff F p _).not.mpr h
  refine ⟨(finrank F L : F)⁻¹ • Algebra.trace F L, ?_, fun x ↦ ?_⟩
  · rw [LinearMap.smul_apply, ← map_one (algebraMap F L), Algebra.trace_algebraMap]
    simp [hn]
  · rw [LinearMap.smul_apply, norm_smul, norm_inv, norm_nat_unit F p _ hn, inv_one, one_mul]
    exact norm_trace F L x

lemma withGalois [Algebra.IsSeparable F L] {P : Prop} (k :
    ∀ (M : Type) [NontriviallyNormedField M] [NormedAlgebra F M] [NormedAlgebra L M]
      [IsScalarTower F L M] [FiniteDimensional F M] [IsGalois F M]
      [IsUltrametricDist M] [CompleteSpace M], P) : P := by
  have : Algebra.IsAlgebraic F (AlgebraicClosure L) := .trans F L _
  let M := normalClosure F L (AlgebraicClosure L)
  have : FiniteDimensional F M := by infer_instance
  have : IsAlgClosure F (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
  have : Algebra.IsSeparable F M := by
    refine (le_separableClosure_iff _ _ _).mp (normalClosure_le_iff.mpr ?_)
    rintro f _ ⟨x, rfl⟩
    change f x ∈ _
    rw [mem_separableClosure_iff, IsSeparable, minpoly.algHom_eq f f.injective]
    exact Algebra.IsSeparable.isSeparable F x
  have : IsGalois F M := by constructor
  let := spectralNorm.nontriviallyNormedField F M
  let := spectralNorm.normedAlgebra F M
  let := spectralNorm.normedAlgebra' F L M
  have : IsUltrametricDist M :=
    .isUltrametricDist_of_isNonarchimedean_norm (isNonarchimedean_spectralNorm (K := F))
  have := FiniteDimensional.complete F M
  exact k M

include F in
omit [IsUltrametricDist F] in
lemma complete_fin : CompleteSpace L := FiniteDimensional.complete F L

end

variable {L : Type} [NormedField L]

abbrev nalgTop {k : Type} [Field k] [Algebra k L] (E : IntermediateField k L) :
    NormedAlgebra E L where
  __ := (inferInstance : Algebra E L)
  norm_smul_le x y := (norm_mul (x : L) y).le

abbrev nalgBot (K : Type) {k : Type} [NormedField K] [Field k] [Algebra k L]
    [Algebra K k] [NormedAlgebra K L] [IsScalarTower K k L]
    (E : IntermediateField k L) : NormedAlgebra K E where
  __ := (inferInstance : Algebra K E)
  norm_smul_le x y := (norm_smul x (y : L)).le

abbrev nontrivially (F L : Type) [NontriviallyNormedField F] [NormedField L]
    [NormedAlgebra F L] : NontriviallyNormedField L where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := F)
    exact ⟨algebraMap F L x, by simpa⟩

end OAI.AlgebraicGeometry.Langlands.Stability
