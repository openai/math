module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.StringImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

public theorem exists_tuned : ∃ c : Cord, @Tuned c := by
  exact StringImpl.tuned

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
