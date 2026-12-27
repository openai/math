module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Workshop

/-!
# Period orbit theorem for realizations

The [period orbit statement](../../Plate/Rzn/Eligible.lean)
gives rationality of local dyadic orbit kernels and relates the Galois
character on a locally stable rational line to its Hodge filtration.

The [bouquet argument](Bouquet.lean) generates
the line flags needed to apply the arithmetic criteria. For the sources,
see *Monodromy and algebraic relations among periods*, §§7–8, and
*Adelic comparison for tensors and Hodge filtrations*, both by OpenAI.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

theorem periodOrbit : Plate.Rzn.PeriodOrbit := by
  exact bouquet workshop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
