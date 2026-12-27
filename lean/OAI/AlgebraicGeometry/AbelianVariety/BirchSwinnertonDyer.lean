module

public import OAI.AlgebraicGeometry.AbelianVariety.LFunctionNonvanishing

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.AbelianVariety

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K]

/-- Strong BSD for an abelian variety over a number field. All choices of
arithmetic data give the same positive leading coefficient. -/
theorem birchSwinnertonDyer (A : Points K) (hA : A.IsAV) :
    Module.Finite ℤ A.rational ∧ (∀ C, Finite (Sha A C)) ∧
    Nonempty (Arithmetic A) ∧ (∃ L, IsHasseWeilLFunction A L) ∧
    ∃ c : ℝ, 0 < c ∧ (∀ X : Arithmetic A, X.B = c) ∧
      ∀ L, IsHasseWeilLFunction A L →
        analyticOrderAt L 1 = A.rank ∧ iteratedDeriv A.rank L 1 / A.rank.factorial = (c : ℂ) := by
  have h := strong K A hA
  obtain ⟨X⟩ := h.data
  obtain ⟨F, hF, _, hr, hc⟩ := exists_with_leading hA X
  refine ⟨(h.height X.C).mw, h.sha, h.data, ⟨F, hF⟩, X.B, h.positive X,
    fun Y => h.unique_B Y X, ?_⟩
  intro L hL
  have he := eq_near_one hA hL hF
  rw [analyticOrderAt_congr he, he.iteratedDeriv_eq]
  exact ⟨hr, hc⟩

end OAI.AlgebraicGeometry.AbelianVariety

end
