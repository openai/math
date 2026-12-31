module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Band
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals

/-!
# Returning charging data on a band

At the long end of charging: cf. Paper II A4.11 and A6.5.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer.Entry

open Analysis.AsymptoticField ThroughLayer ChamberSolution
open scoped FastPack

variable [Scale] [Capacity]

/-- Charging film, varying over inputs without kick. -/
class BandCore where
  band : Band
  swatch : Request → Swatch

export BandCore (band swatch)

variable [Params] [MovingLoop] [MovingLoop.Wind] [Annals] [BandCore]

/-- Uniform good family on the request set (including loose stress),
with physical readout for full inputs on the working stress disk.
Indeed kicks don't matter at entry. -/
class BandLaw : Prop where
  good : band.Good
  ok {r : Request} : r.OK → band.OK (swatch r)
  plot {r : 𝓡 → Request} : Disc r → (∀ z, ‖z‖ < 1 → (r z).OK) →
    band.Plot (fun z => swatch (r z))
  represents {p : Prompt} {σ} : p.OK → σ ∈ disk →
    band.Represents (swatch (p.request σ)) (Annals.layer p (ChargingGeometry.entry, σ))

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
