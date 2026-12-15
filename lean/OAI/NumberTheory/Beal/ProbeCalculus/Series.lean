module
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.PriceModel

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

/-- An ultralimit laboratory for the reading calculus. -/
structure Series (u : Ultrafilter ι) where
  lab : ι → PriceModel

end OAI.NumberTheory.Beal.ProbeCalculus
