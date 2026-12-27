module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Hue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.LeadingEC

/-!
# Prices in dimension one without the general signed BSD coefficient
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

theorem prices_ec (A : AV ℚ) (h : A.dim = 1) : A.Prices := by
  exact P8.Packet.prices_of_leading A (P7.leading_ec ⟨A,h⟩)
    (fun χ => χ.sound_ec ⟨A,h⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
