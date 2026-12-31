module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Interface
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Growth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.Sky
import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Infinite

/-! The price-to-pressure argument. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Bose

public theorem conclusion
    [PlacementAPI] [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI]
    [ScoreAPI] [ScalarAPI] [NuAPI] : Interface where
  noArbitrage C _ _ _ _ m X hx A _ _ f ι _ := by
    have ok : (represented C).ok A := ⟨X,hx,⟨f⟩⟩
    obtain ⟨p,law,active⟩ := grove m ι
    obtain ⟨_,alpine⟩ := m 0
    obtain ⟨small⟩ := finite_rates law.toLaw (represented_stable alpine) active ok
    obtain ⟨rates⟩ := small.grow
    exact Optic.Sky.noArbitrage ⟨p,law,rates⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
