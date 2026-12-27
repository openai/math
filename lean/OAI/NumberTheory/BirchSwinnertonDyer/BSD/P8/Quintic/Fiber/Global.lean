module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Prior
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Light
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Heights

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common P6.Three89

/-- Sha order and accompanying calculations, via the BSD formula. -/
public theorem ceiling [NumberField H] [Places H] : Ceiling F1.toAV (F1.pairing R R) := by
    obtain ⟨hw,ht⟩ := period_tamagawa
    refine balance F1 R mwF1 calm hw ht ?_
    rw [show 80 * (F1.period:ℂ)^5 * F1.pairing R R / 121 = 80 / 121 * (F1.period:ℂ)^5 * F1.pairing R R by ring]
    exact over_lead

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
