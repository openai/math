module

public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.InitialGlobal
import OAI.NumberTheory.Beal.Klein.InitialLocal
import OAI.NumberTheory.Beal.Klein.InitialRun

/-!
# (3,4,7): from a solution to a lattice and candidate

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

public theorem candidateGoal [PhysicalTheory] [GeometryTheory] : SiftGoal → CandidateGoal :=
  candidate_of_local (local_of_checked checked)

end OAI.NumberTheory.Beal.Klein.Initial
