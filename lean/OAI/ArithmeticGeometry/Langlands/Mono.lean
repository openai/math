module

public import OAI.NumberTheory.Langlands.ConditionMap
public import OAI.NumberTheory.Langlands.RingModel

/-!
# Period ring input to monotonicity
-/

public section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

instance [PeriodRings] [PeriodRingModel] : BK.Mono where
  map_smul g x := (BdR.smul_cris g x).symm

end OAI.ArithmeticGeometry.Langlands
