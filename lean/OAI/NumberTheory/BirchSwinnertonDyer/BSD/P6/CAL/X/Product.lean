module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Orbits.Orbits

namespace OAI.NumberTheory.BirchSwinnertonDyer

/-- The product rule on the auxiliary curve, via the chain. -/
public theorem BSD.P6.CAL.X.productRule : BSD.P6.CAL.Kol.ProductRule := by
  exact BSD.P6.CAL.X.Orbits.products

end OAI.NumberTheory.BirchSwinnertonDyer
