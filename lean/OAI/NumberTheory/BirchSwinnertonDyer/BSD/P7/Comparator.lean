module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ComparatorImpl


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

public theorem nonvanishing_spec : BSDSpec.P7.Nonvanishing := by
  exact nonvanishing_pf

public theorem cancellation_spec : BSDSpec.P7.Cancellation := by
  exact cancellation_pf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
