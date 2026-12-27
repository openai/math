module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Fourier.FIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.ModularBuild.Modular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Kernel


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

theorem ready : ∃ G : ℂ → ℂ → ℂ, Expansion G := by
  obtain ⟨G, h⟩ := exists_solution ModularBuild.modular
  exact ⟨G, Fourier.expansion h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
