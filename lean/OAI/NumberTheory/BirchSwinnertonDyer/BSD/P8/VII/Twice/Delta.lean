module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Kappa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern.LanternShine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice

open Common CategoryTheory LineBundle

variable {F : Type} [Field F] [CharZero F]

theorem duplication_field (x : J.pts F) :
    S (κ x) = 0 ∧ ∃ c : F, c ≠ 0 ∧ δ (κ x) = c • κ ((2 : ℕ) • x) := by
  exact ⟨Lantern.surface x,Lantern.duplication x⟩

/-- Section form of the Kummer coordinates. -/
theorem kappa_sections :
    let L := J.pol.L * J.pol.L.pull (-𝟙 J.toGS).space
    ∃ s : Fin 4 → L.Section, Generated s ∧
      ∀ {K : Type} [Field K] [CharZero K] (x : J.pts K),
        ∃ a : (L.fiber x).Frame, ∀ i, a.coord ((s i).app x) = κ x i := by
  exact Lantern.sections

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice
