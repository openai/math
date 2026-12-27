module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.LocalSystem
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

public theorem localPairAdd_eq {B : P4.Basin} (d : P4.Invariant.Datum B) S hs p hp :
    localPairAdd d S hs p hp = localPairImpl d S hs hp := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
