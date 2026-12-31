module

public import OAI.NumberTheory.Langlands.AG.RealCoeff

/-! # Rational to real coefficients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.RealCoeff
open scoped TensorProduct

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def ratIn : (ℚ ⊗[ℤ] M) →ₗ[ℚ] RealCoeff M :=
  LinearMap.liftBaseChange _ of.toIntLinearMap

lemma ratIn_tmul (q : ℚ) (x : M) : ratIn (q ⊗ₜ[ℤ] x) = q • of x :=
  LinearMap.liftBaseChange_tmul ..

lemma rational_ratIn (x : ℚ ⊗[ℤ] M) : Rational (ratIn x) := by
  induction x with
  | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | tmul q a => rw [ratIn_tmul]; exact (rational_of a).smul q

lemma clear_rat (x : ℚ ⊗[ℤ] M) : ∃ n : ℕ, 0 < n ∧ ∃ a, n • x = (1 : ℚ) ⊗ₜ[ℤ] a := by
  induction x with
  | add x y hx hy =>
    obtain ⟨n, hn, a, ha⟩ := hx
    obtain ⟨m, hm, b, hb⟩ := hy
    refine ⟨m*n, Nat.mul_pos hm hn, m • a + n • b, ?_⟩
    rw [smul_add, mul_smul, ha, Nat.mul_comm, mul_smul, hb]
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  | tmul q a =>
    refine ⟨q.den, q.den_pos, q.num • a, ?_⟩
    rw [TensorProduct.smul_tmul', nsmul_eq_mul, Rat.den_mul_eq_num]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_one]

lemma ratIn_injective : Function.Injective (ratIn (M := M)) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨n, hn, a, ha⟩ := clear_rat x
  have h : of a = 0 := by
    simpa [hx, ratIn_tmul] using (congrArg ratIn ha).symm
  obtain ⟨m, hm, e⟩ := torsion h
  have : ((m*n : ℕ) : ℚ) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, mul_smul, ha, ← TensorProduct.tmul_smul, e,
      TensorProduct.tmul_zero]
  have hmn : ((m*n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  rw [← inv_smul_smul₀ hmn x, this, smul_zero]

lemma Rational.exists_ratIn {x : RealCoeff M} (h : Rational x) : ∃ y, ratIn y = x := by
  obtain ⟨n, hn, a, ha⟩ := h
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact ⟨(n : ℚ)⁻¹ ⊗ₜ[ℤ] a, by
    rw [ratIn_tmul, ← ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn']⟩

lemma ratIn_baseChange (f : M →+ N) (x : ℚ ⊗[ℤ] M) :
    ratIn (f.toIntLinearMap.baseChange ℚ x) = map f (ratIn x) := by
  induction x with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul q a =>
    rw [LinearMap.baseChange_tmul, ratIn_tmul, ratIn_tmul, map_rat_smul, map_of]
    rfl

end OAI.NumberTheory.Langlands.AG.RealCoeff
