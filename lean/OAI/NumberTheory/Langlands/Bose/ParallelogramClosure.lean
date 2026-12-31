module

public import OAI.NumberTheory.Langlands.Bose.Parallelogram
import OAI.NumberTheory.Langlands.Bose.Single
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-! # Closure: Bose detects parallelogram law -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor

public theorem parallelogram : Parallelogram := by
  intro X K _ _ _ p τ hp hz hf x y
  let φ : ℂ →ₗ[ℝ] X :=
    Complex.reLm.smulRight x + Complex.imLm.smulRight y
  have h1 : φ 1 = x := by simp [φ]
  have h2 : φ Complex.I = y := by simp [φ]
  have hp' := hp.along φ
  have hf' : (p.along φ).FlatGap τ :=
    ⟨fun z u v => by simp [Price.along_gap, hf.add],
     fun a u v => by simp only [Price.along_gap, map_smul, hf.smul]⟩
  have := sheetAPI
  let σ : Stage ℂ K := ⟨_, τ, 1, zero_lt_one, hp', hp'.sheet, hf', hz⟩
  have A : Appraisal σ.dist 1 0 :=
    Single.appraisal σ 0 0 (.zero _) _ rfl
  simpa [Stage.dist, σ, Price.along_gap, h1, h2] using
    A.parallelogram σ.dist_nonneg σ.dist_smul 1 Complex.I

end OAI.NumberTheory.Langlands.Bose
