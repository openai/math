module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.HomeMover
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cableway
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw

/-!
# TravelKit: low travel law list
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply Emission

/-- Collection of cross-cutting movement laws used here.
All low constituents are Prop classes. No Day-Level kit or Tape assumptions here;
Ground era signatures will spell out additional classes such as
`GenericKit`, `Serre.Available`, `VelocityKit`. -/
class TravelKit : Prop where
  mint : MintLaw
  roof : DG.RoofLaw
  pricing : Probe.PricingAPI
  paving : PavingLaw
  bearing : BearingLaw
  charter : CharterLaw
  cableway : CablewayLaw
  mover : HomeMover
  harbor : HarborLaw
  grow : Theme.GrowLaw
  cable : CableKit
  bare : BareLaw
  bup : BUP.Law
  enlarge : EnlargeLaw

  canvas : CanvasLaw
  day : DayLaw
  cast : CastLaw
  dial : PIT.Forge.DialLaw
  kite : Sweep.KiteAPI
  pinion [Probe.PricingAPI] : Sweep.PinionAPI

namespace TravelKit
attribute [instance low] mint roof pricing paving bearing charter cableway mover harbor
  grow cable bare bup enlarge canvas day cast dial kite pinion
end TravelKit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
