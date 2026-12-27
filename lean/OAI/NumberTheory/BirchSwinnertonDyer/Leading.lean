module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ViaRelative


namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P8.VII

public theorem BSD.P8.VII.exact_j : BSDSpec.P8.VII.Exact J.spec :=
  exact_from_base (P7.strong_via_rel J)

/-- The explicit leading coefficient and individual derivatives. -/
public theorem BSDSpec.P8.VII.leading : Leading :=
  ⟨_,_,_,results,exact_j⟩

end OAI.NumberTheory.BirchSwinnertonDyer
