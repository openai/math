module

public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
import OAI.NumberTheory.Langlands.ArchRS.RecFE
import OAI.NumberTheory.Langlands.ArchRSOverlap
import OAI.NumberTheory.Langlands.ArchRS.Toolkit

import OAI.NumberTheory.Langlands.Arch.PrincipalClosure
import OAI.NumberTheory.Langlands.Arch.CrudeClosure
import OAI.NumberTheory.Langlands.Arch.IntegralClosure
import OAI.NumberTheory.Langlands.Arch.Rect.RectBoundsClosure
import OAI.NumberTheory.Langlands.Arch.Rect.RectFormulaClosure
import OAI.NumberTheory.Langlands.Arch.Rect.RectGenerationClosure

/-! # Archimedean Rankin–Selberg integral FE -/

namespace OAI.NumberTheory.Langlands.ArchRS

public theorem integralFE : IntegralFE := by
  suffices RecKit from integralOfRecKit
  exact ⟨toolkit, Arch.principalWh, Arch.crudeWh, Arch.decayIntegral, Arch.Rect.hasEstimates,
    Arch.Rect.hasFormulas, Arch.Rect.hasGeneration⟩

public theorem overlapFE : OverlapFE := by
  exact @overlapOfIntegral toolkit integralFE

end OAI.NumberTheory.Langlands.ArchRS
