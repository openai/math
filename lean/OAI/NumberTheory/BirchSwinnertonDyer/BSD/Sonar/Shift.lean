module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead

/-!
# Translation of the leading-coefficient specifications
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Abelian BSD.Common

variable {K : Type} [Field K] [NumberField K]

lemma shift_leading {D : EulerProduct K} {r : ℕ} {c : ℂ} :
    D.HasLeading r c ↔ HasLead (fun z => D.L (1+z)) r c := by
  constructor
  · rintro ⟨f,a,e,n,o,rfl⟩
    let g z := f (1+z)
    have b : AnalyticOnNhd ℂ g {z | 0 < z.re ∨ z = 0} := fun z hz =>
      (a (1+z) (by simpa using hz)).comp (analyticAt_const.add analyticAt_id)
    refine HasLead.nat_iff.mpr ⟨g,b, fun z hz => e _ (by simp; linarith),
      fun z hz => n _ (by simpa), ?_, ?_⟩
    · rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (b 0 (.inr rfl))]
      simpa [g,iteratedDeriv_comp_const_add] using
        (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (a 1 (.inr rfl))).mp o
    · simp [g,iteratedDeriv_comp_const_add]
  · intro h
    simpa [EulerProduct.HasLeading] using h.unshift


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
