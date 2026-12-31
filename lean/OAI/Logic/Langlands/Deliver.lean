module

public import OAI.NumberTheory.Langlands.GenerationGraph
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.RankAPI

import OAI.CategoryTheory.Langlands.Close
import OAI.Logic.Langlands.RealizationClosure
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-! Unconditional closure of generation. -/

namespace OAI.Logic.Langlands

open CategoryTheory.Langlands NumberTheory.Langlands

public instance generationAPI : GenerationAPI := by
  let := genTools
  exact GenTools.generation

public instance captureAPI : CaptureAPI := by
  let := genTools
  exact GenTools.capture

public instance rankGenerationAPI : RankGenerationAPI := by
  let := genTools
  exact GenTools.rankGeneration

end OAI.Logic.Langlands
