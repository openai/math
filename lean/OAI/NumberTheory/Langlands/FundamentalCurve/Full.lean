module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Horizon
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.CalibrationRecovery
import OAI.NumberTheory.Langlands.FundamentalCurve.FarBlock.Block
import OAI.NumberTheory.Langlands.PNT.Hecke

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveCalibration.proved : HaveCalibration := by
  exact calibration_of_exists (@FarBlock.exists_goodBeta PNT.primeTheorem)

public theorem EnoughCurve.proved : EnoughCurve := by
  exact @EnoughCurve.of_deps HaveCurve.proved HaveHorizon.proved
    HaveCalibration.proved HaveUnaryGates.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
