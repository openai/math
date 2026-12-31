module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rational
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixFrob
import Mathlib.Tactic.FieldSimp

/-!
# Compatibility with transpose and Frobenius
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E] [ChainOrientation p k n E]
  [CorrMatrixLaws p k n E]

section
variable [PairProper p k n E] [ChainOrientationLaws p k n E]

private lemma factor_identity {a : Idxs A} {b : Idxs B} (u : Fix.Frac n E ℚ)
    (h : u ≠ 0 → paint (Fix.z ℚ) a = paint (Fix.z ℚ) b) :
    u * basisFactor (Fix.z ℚ) b / basisFactor (Fix.z ℚ) a *
      Fix.total (Fix.z ℚ) a / Fix.total (Fix.z ℚ) b =
    (-1) ^ (tint A + tint B) * u * basisFactor (Fix.z ℚ) a /
      basisFactor (Fix.z ℚ) b := by
  by_cases hu : u = 0
  · simp [hu]
  rw [div_eq_iff (Fix.total_ne_zero (Fix.z_injective _) b),
    total_paint (Fix.z_injective _), total_paint (Fix.z_injective _), h hu,
    pow_add]
  have a0 := basis_ne (Fix.z_injective ℚ) a
  have b0 := basis_ne (Fix.z_injective ℚ) b
  field_simp
  rw [← pow_mul, Nat.mul_comm, pow_mul]; simp

lemma Realizes.transpose {α : Corr p k A B} {f : Mat A B ℚ}
    (ha : Realizes α f) (hf : Intertwines (qmap (Fix.Frac n E ℚ) f)) :
    Realizes (Corr.transpose α) (((-1 : ℚ) ^ (tint A + tint B)) • fᵀ) := by
  refine ⟨ha.mid.transpose, fun a b => ?_⟩
  rw [Corr.loc_transpose ha.mid.degree, ha.loc, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one]
  refine factor_identity _ fun h => hf.paint_eq (Fix.z_injective _) ?_
  simpa [qmap_apply] using h

lemma Realizes.transpose' {α : Corr p k A B} {f : Mat A B ℚ}
    (ha : Realizes α f) (hf : Intertwines (qmap (Fix.Frac n E ℚ) f)) :
    Realizes (((-1 : ℚ) ^ (tint A + tint B)) • Corr.transpose α) fᵀ := by
  have h := (ha.transpose hf).smul ((-1 : ℚ) ^ (tint A + tint B))
  rw [smul_smul, ← mul_pow] at h
  simpa using h

end

variable {θ : Equiv.Perm E} [CorrMatrixFrob p k n E]

private lemma reindex_basis (θ : Equiv.Perm E) (a : Idxs A) :
    Fix.reindex θ.symm (basisFactor (Fix.z ℚ) (Idxs.rename θ A a)) =
      basisFactor (Fix.z ℚ) a := by
  rw [basis_rename]
  refine (map_basis _ (Fix.reindex θ.symm).toRingHom a).trans ?_
  congr 1
  ext
  simp

lemma Realizes.baseF {α : Corr p k A B} {f : Mat A B ℚ}
    {β : Corr p k (relabel θ A) (relabel θ B)}
    (ha : Realizes α f) (hb : Realizes β (rename θ f)) (d : ℤ) :
    Corr.baseF d θ β =
      ((p : ℚ) ^ (d * (((wordDim A : ℤ) - wordDim B) / 2))) • α := by
  have h := hb.mid.degree
  simp only [relabel, wordDim_map] at h
  apply CorrMatrixLaws.inj (Corr.baseF_degree d θ h) (ha.mid.smul _).degree
  ext b a
  rw [CorrMatrixFrob.loc_baseF _ _ h, map_smul, Matrix.smul_apply, ha.loc,
    hb.loc, rename_apply, map_div₀, map_mul, map_ratCast, reindex_basis,
    reindex_basis, Rat.smul_def, Rat.cast_zpow, Rat.cast_natCast]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
