module

public import OAI.Geometry.PlaneColoring.Pipes.CensusTest.Census
public import OAI.Tactic.FiniteModel.Certificate

/-!
Every standard signature at the root matches a pattern in the pipe census.
-/

public section

namespace OAI.Geometry.PlaneColoring.Pipes.CertCensus

#verify_finite_model CensusTest.Rules => CensusTest.Query from "FiniteModel/PipeCensus"

end OAI.Geometry.PlaneColoring.Pipes.CertCensus
