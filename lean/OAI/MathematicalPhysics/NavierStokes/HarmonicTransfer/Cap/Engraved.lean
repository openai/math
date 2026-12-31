module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Crown
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Platform
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Pattern

/-! # Realizing the profiles

The cap field (Crown), with a startup factor, is precisely the harmonic
extension associated to the rectification pattern of the backdrop.
This needs enough extra line capacity according to the cap degree.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap

open Analysis.AsymptoticField Set Bore
open scoped FastPack

variable [Scale]

/-- Unit plate carrier without modulation or taper. -/
def plateCarrier : Skt :=
  (-(2 * kd) * Rectification.strength) • Rectification.tone Label.plate 1

variable [ExRad] [Platform]

class PlateMatch [PlateMode] : Prop where
  slip : PlateMode.slip.Match PlateMode.v
  jet : ∀ x ∈ bore, JetBound {v | ‖v‖ ≤ ‖kd‖⁻¹} PlateMode.v x (‖Ad‖ * ‖kd‖ ^ 5)
  realize : ∀ t ∈ timeTile.dom, ∀ x ∈ bore, strand (Vel plateCarrier) Label.plate (t, x) =
    wave (-(2 * kd) * t) • PlateMode.v x

variable [Params] [Capacity] [Modulation] [Backdrop] [Ornament]

class Engraved : Prop where
  realize : ∀ s ∈ slow, ∀ x ∈ bore,
    combR (Vel (Packet.gz Rectification.pattern)) (emissionTimescale * s, x) =
      (cre (Time.alpha (emissionTimescale * s))) ^ 2 • Ornament.crown.velocity s x
  gap : ∀ s ∈ slow, cre (Backdrop.gap (emissionTimescale * s)) =
    2 * Modulation.f s * outer + 2 * Rectification.basic
  gap_pos : ∀ t ∈ timeTile.dom, 0 < cre (Backdrop.gap t)
  gap_lower : ∀ t ∈ timeTile.dom, Real.exp (1.005 * Ex.g) ≤ ‖cre (Backdrop.gap t)‖
  gap_upper : ‖Backdrop.gap‖ ≤ ‖outer‖

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
