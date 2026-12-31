module

public import OAI.NumberTheory.Langlands.Tensor.Flats
public import OAI.NumberTheory.Langlands.Tensor.Modular
import OAI.Geometry.Langlands.EF.External.Conclude
import OAI.NumberTheory.Langlands.Tensor.ModularClosure
import OAI.NumberTheory.Langlands.Tensor.PoweringClosure
import OAI.NumberTheory.Langlands.Tensor.SpectrumClosure
import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.Geometry.Langlands.EF.Template.Principle
import OAI.Geometry.Langlands.EF.GlueClosure

/-!
# Closure: Modular Euclidean flats

Integration (as first committed, still depends on placeholders).
-/

public section

namespace OAI.Geometry.Langlands.EF

open NumberTheory.Langlands.Tensor

theorem rational : Comparisons.Flats (Modular (K := ℚ)) := by
  exact @External.conclude modularAPI spectrumAPI modularExtensionAPI curvatureAPI poweringAPI
    extensionAPI glue (@Template.principle)

end OAI.Geometry.Langlands.EF
