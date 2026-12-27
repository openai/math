module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Proof

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

public theorem exists_joint (u : Factorial) : ∃ J : Joint u, J.Full := by
  exact Joint.realization u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
