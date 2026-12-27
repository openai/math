module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong

/-!
# Prices for all abelian varieties
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

theorem prices (A : AV ℚ) : A.Prices := by
  exact P8.Packet.prices_of_leading A (fun _ => P7.strong_bsd _)
    (fun χ _ z _ => P8.Packet.twistValues _ A.spec_isAV _ (χ.twistLine_geo_open z))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
