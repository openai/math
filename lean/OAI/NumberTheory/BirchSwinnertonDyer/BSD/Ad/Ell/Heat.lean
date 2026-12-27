module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.HeatScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Press

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

/-- Heat estimate from theta. After `T` heat steps, the bound controls the sum
of the integrated squared displacement and `T` times the energy of the resulting
field. -/
public theorem heat : HeatBound := by
  exact heat_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
