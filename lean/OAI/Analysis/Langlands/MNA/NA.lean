module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Nonarchimedean matrix sup norms

Use `open scoped OAI.Analysis.Langlands.MNA` **instead** of `Matrix.Norms.Elementwise`.
Same sup norm; we align topologies for instance search.
Sup norm instances work generally; in the ultrametric setting we additionally
supply normed ring/algebra instances.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.Langlands.MNA

variable {m n l R S 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype l]

section

variable [SeminormedAddCommGroup R]

scoped instance seminormed : SeminormedAddCommGroup (Matrix m n R) where
  __ := Matrix.seminormedAddCommGroup
  toUniformSpace := inferInstance

scoped instance [IsUltrametricDist R] : IsUltrametricDist (Matrix m n R) :=
  inferInstanceAs (IsUltrametricDist (m → n → R))

scoped instance [SeminormedRing 𝕜] [Module 𝕜 R] [IsBoundedSMul 𝕜 R] :
    IsBoundedSMul 𝕜 (Matrix m n R) :=
  Matrix.isBoundedSMul

scoped instance [SeminormedRing 𝕜] [Module 𝕜 R] [NormSMulClass 𝕜 R] :
    NormSMulClass 𝕜 (Matrix m n R) :=
  Matrix.normSMulClass

scoped instance [NormedField 𝕜] [NormedSpace 𝕜 R] : NormedSpace 𝕜 (Matrix m n R) :=
  Matrix.normedSpace

lemma entry_le (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  Matrix.norm_entry_le_entrywise_sup_norm A

lemma norm_map_le [SeminormedAddCommGroup S] (A : Matrix m n R)
    {f : R → S} (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg _)]
  exact fun i j ↦ (hf _).trans (entry_le A i j)

end

scoped instance normed [NormedAddCommGroup R] : NormedAddCommGroup (Matrix m n R) where
  __ := Matrix.normedAddCommGroup
  toPseudoMetricSpace := seminormed.toPseudoMetricSpace

section

variable [SeminormedRing R] [IsUltrametricDist R]

open IsUltrametricDist
open scoped Matrix

lemma norm_dotProduct_le (x y : n → R) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦
    (norm_mul_le ..).trans <| mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
      (norm_nonneg _) (norm_nonneg _)

lemma mul_le (A : Matrix m n R) (B : Matrix n l R) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.norm_le_iff (by positivity : 0 ≤ ‖A‖ * ‖B‖)).mpr fun i j ↦
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦
      (norm_mul_le ..).trans <| mul_le_mul (entry_le A i k) (entry_le B k j)
        (norm_nonneg _) (norm_nonneg _)

lemma mulVec_le (A : Matrix m n R) (x : n → R) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact entry_le A i

lemma vecMul_le (A : Matrix m n R) (x : m → R) : ‖x ᵥ* A‖ ≤ ‖x‖ * ‖A‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun _ ↦ entry_le A _ i

variable [DecidableEq n]

scoped instance seminormedRing : SeminormedRing (Matrix n n R) where
  __ := (inferInstance : Ring (Matrix n n R))
  __ := seminormed
  norm_mul_le := mul_le

scoped instance [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (Matrix n n R) where
  __ := (inferInstance : Algebra 𝕜 (Matrix n n R))
  norm_smul_le r x := norm_smul_le r x

end

scoped instance normedRing [NormedRing R] [IsUltrametricDist R] [DecidableEq n] :
    NormedRing (Matrix n n R) where
  __ := (inferInstance : Ring (Matrix n n R))
  __ := normed
  norm_mul_le := mul_le

end OAI.Analysis.Langlands.MNA
