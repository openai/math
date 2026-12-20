module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.ST

/-- Rankin upper bound on prime second moment. -/
public class RankinService : Prop where
  bound (E : Curve) : RankinBound E.tr

end OAI.NumberTheory.BSD.RADCOM.ST
