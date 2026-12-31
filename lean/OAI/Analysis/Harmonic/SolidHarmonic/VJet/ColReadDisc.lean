module

public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-! Analyticity of cavity fits along discs. -/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

public section

namespace SolidHarmonic.VJet.Reader

open AsymptoticField

variable [Scale] [HarmFrame]

theorem apply_disc (s : Reader) (d : ℕ) {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) s.domain)
    (hd : ∀ x ∈ s.domain, Disc (fun z => f z x)) :
    Disc (fun z => s.apply d (f z)) := by
  simp only [apply_eq]
  refine Disc.spaceIntegral (fun x => ?_) (fun z hz => s.space d (hf z hz))
  by_cases hx : x ∈ s.domain
  · exact (hd x hx).map _
  · simp only [s.kernel_zero d hx]
    exact Disc.const _

end SolidHarmonic.VJet.Reader

end

end OAI.Analysis.Harmonic
