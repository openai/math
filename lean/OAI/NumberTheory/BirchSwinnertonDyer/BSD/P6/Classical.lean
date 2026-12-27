module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Common

theorem elliptic_bsd (E : EC ℚ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → E.pts ℚ} (h : IsMWBasis P) :
    Finite E.Sha ∧
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s : ℂ | 1 < s.re ∨ s = 1} ∧
      (∀ s : ℂ, 3/2 < s.re → f s = E.L s) ∧
      (∀ s : ℂ, 1 < s.re → f s ≠ 0) ∧
      analyticOrderAt f 1 = E.rank ∧
      iteratedDeriv E.rank f 1 / E.rank.factorial =
        (E.period * (Matrix.of fun i j ↦ E.pairing (P i) (P j)).det * Nat.card E.Sha /
          (E.torsCount : ℝ)^2 * (∏ᶠ v, E.tamagawa v : ℕ) : ℝ) := by
  rw [← E.B_formula h]
  obtain ⟨a,-,b⟩ := P7.leading_coefficient E.toAV
  exact ⟨a,b⟩

theorem strong_elliptic : BSDSpec.Elliptic.Strong := by
  apply Comparator.Elliptic.strong
  intro E
  obtain ⟨h,-,f,a,b,-,c⟩ := P7.leading_coefficient E.toAV
  refine ⟨h,f,a.mono ?_,b,c⟩
  rintro s (hs|⟨hi,hr⟩)
  · exact Or.inl (lt_trans (by norm_num) hs)
  · rcases hr.lt_or_eq with hr|hr
    · exact Or.inl hr
    · exact Or.inr (Complex.ext hr.symm hi)

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem value_quotient {ι : Type*} [Fintype ι] (A : ι → AV K) (n : ι → ℤ) :
    HasLead (fun z ↦ ∏ i, (A i).euler.L z ^ n i) (∑ i, (A i).rank * n i)
      (∏ i, ((A i).B : ℂ) ^ n i) :=
  HasLead.prod _ (fun i _ ↦ (P7.strong_bsd (A i)).zpow (n i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
