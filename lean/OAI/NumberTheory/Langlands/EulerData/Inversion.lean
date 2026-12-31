module

public import OAI.NumberTheory.Langlands.EulerData.Inversion.InversionAPI
import OAI.NumberTheory.Langlands.IsWeilTest.InvertsWeil
import OAI.NumberTheory.Langlands.HalfInversion
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.NumberTheory.Langlands.EulerAnalytic

public section

open Complex Filter

namespace OAI.NumberTheory.Langlands.EulerData

theorem inversion : Inversion where
  half {K _ _ D} hc {f} hf := by
    obtain ⟨s, hs, e⟩ := hc.explicit_right
    filter_upwards [hs] with σ hσ
    obtain ⟨hsum,_,ha⟩ := @e σ (show (σ : ℂ).re ∈ s from hσ)
    rw [← D.explicit_half hf.hasCompactSupport]
    have hv := D.explicit.halfInversion (hf.inverts_vertical σ) hsum
      (by simpa [explicit] using ha) (fun _ _ ↦ hf.traceTest.archIntegrable _)
    refine hv.congr (fun t ↦ ?_) rfl
    rw [(@e (σ+I*t) (show ((σ:ℂ)+I*t).re ∈ s by simpa)).2.1]

end OAI.NumberTheory.Langlands.EulerData
