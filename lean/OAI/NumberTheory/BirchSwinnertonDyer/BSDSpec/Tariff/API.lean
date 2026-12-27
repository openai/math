module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Booking

/-!
# Weight-two comparison
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

theorem price : Price Trace.canonical := by
  exact Price.booked

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
