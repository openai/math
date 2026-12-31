module

public import OAI.NumberTheory.Langlands.PadicIndices
public import OAI.NumberTheory.Langlands.LocalDifferent
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Absolute ramification indices and different exponent
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Absolute ramification index. -/
@[expose] def absRamIndex : ℕ := ramIndex ℚ_[(resChar K).val] K

/-- Absolute residue degree. -/
@[expose] def absResDegree : ℕ := resDegree ℚ_[(resChar K).val] K

/-- Absolute different exponent. -/
@[expose] def absDiffExp : ℕ := diffExp ℚ_[(resChar K).val] K

lemma absRamIndex_pos : 0 < absRamIndex K :=
  letI := resAlgebra K
  ramIndex_pos ..

lemma absResDegree_pos : 0 < absResDegree K :=
  letI := resAlgebra K
  resDegree_pos ..

lemma absRamIndex_mul_absResDegree : absRamIndex K * absResDegree K = absDegree K := by
  let := resAlgebra K
  rw [absRamIndex, absResDegree, ramIndex_mul_resDegree,
    absDegree_eq_padic_finrank (resChar K).val K]

lemma ord_resChar : ord K ((resChar K).val : K) = absRamIndex K :=
  letI := resAlgebra K
  ord_p _ _

lemma resCard_eq_resChar_pow : resCard K = (resChar K).val ^ absResDegree K := by
  let := resAlgebra K
  rw [resCard_eq_pow ℚ_[(resChar K).val] K, resCard_padic, absResDegree]

section
variable (p : ℕ) [Fact p.Prime] [A : Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K]

lemma resChar_val_eq : (resChar K).val = p := by
  rw [resChar_extension ℚ_[p] K, resChar_padic]

lemma absRamIndex_eq : absRamIndex K = ramIndex ℚ_[p] K := by
  have := resChar_val_eq K p
  subst p
  rfl

lemma absResDegree_eq : absResDegree K = resDegree ℚ_[p] K := by
  have := resChar_val_eq K p
  subst p
  rfl

lemma absDiffExp_eq : absDiffExp K = diffExp ℚ_[p] K := by
  have := resChar_val_eq K p
  subst p
  rfl
end

variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L]

private theorem tower :
    absRamIndex K * ramIndex K L = absRamIndex L ∧
    absResDegree K * resDegree K L = absResDegree L ∧
    absDiffExp L = diffExp K L + ramIndex K L * absDiffExp K := by
  let p := (resChar K).val
  let : NormedAlgebra ℚ_[p] K := resAlgebra K
  let := compNormedAlgebra ℚ_[p] K L
  rw [absRamIndex_eq L p, absResDegree_eq L p, absDiffExp_eq L p]
  exact ⟨ramIndex_mul ℚ_[p] K L, resDegree_mul ℚ_[p] K L, diffExp_tower ℚ_[p] K L⟩

lemma absRamIndex_mul : absRamIndex K * ramIndex K L = absRamIndex L :=
  (tower K L).1

lemma absResDegree_mul : absResDegree K * resDegree K L = absResDegree L :=
  (tower K L).2.1

lemma absDiffExp_tower : absDiffExp L = diffExp K L + ramIndex K L * absDiffExp K :=
  (tower K L).2.2

end OAI.NumberTheory.Langlands
