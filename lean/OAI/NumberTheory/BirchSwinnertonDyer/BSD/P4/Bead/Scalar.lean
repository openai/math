module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScalarImpl

/-!
# Scalar identification by CM
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
variable {C : Context} (B : Bead C)

theorem graph_eq (z : ℂ) : B.graph z = B.cMass z := by
  exact ScalarImpl.graph_eq B z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
