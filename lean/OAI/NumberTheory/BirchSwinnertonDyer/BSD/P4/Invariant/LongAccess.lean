module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Long
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Long
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cargo

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
open OpenPort

theorem longYAdd_eq {B : Basin} (d : Datum B) (p : Port) :
    longYAdd d p = pairAdd (cargo B p) (InkCat.entMinors d) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
