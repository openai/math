module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Interface
import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Conclusion
import OAI.NumberTheory.Langlands.Bose.NuClosure
import OAI.NumberTheory.Langlands.Bose.ScalarClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

public theorem proved : Interface := by
  exact @conclusion Tensor.placementAPI Tensor.gaugeAPI Tensor.widthAPI
    Tensor.curvatureAPI Tensor.extensionAPI Tensor.scoreAPI Bose.scalarAPI Bose.nuAPI

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
