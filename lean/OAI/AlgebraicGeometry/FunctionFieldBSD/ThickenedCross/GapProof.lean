module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Results
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Principal
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.AdequateProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapInternal

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Panel Detection

instance [ExpansionLaw] [PrincipalLaw] [RecoveryLaw] [DetectionLaw] : GeometricGapLaw where
  gap B := geometric_gap B.adequate

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
