module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Stability
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Stage.Contrast
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Sever
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Spectrum
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.PathEnd

/-!
# Coda closure

Cocycle splitting rules out a stable, pinnable edge of the prescribed array law.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

theorem obstruction : Obstruction := by
  intro W _ B L _ _ _ _ pack split r ρ μ h₀ h₁ f law j p present flicker
  let story : Story p := ⟨pack, r, μ, law, present⟩
  obtain ⟨D, ⟨s⟩⟩ := Scene.block story
  have turn : TurnCut μ := Stage.turnCut ⟨story, D, s⟩ flicker split
  have edge := spectral law turn
  obtain ⟨i, i', k, c, b, w, hii, hik, hik', hcb, fresh, discrepancy⟩ :=
    Mosaic.path_witness f law h₀ h₁
  exact discrepancy (edge_sever law edge hii hik hik' hcb w fresh)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
