module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Landmarks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RectangleSave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PacketAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ActivateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.ObserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Licensed

/-!
# Combined backbone interface: YX → W → P

A package used as hypothesis only in late-stage closures. Internal code
should just assume the APIs individually. With `[VerticalSystem] [WP.Results]`
the APIs should synthesize as instances (only those of interest downstream
as well as landmark targets included).
-/

public section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP

class Results [VerticalSystem] : Prop where
  law : VerticalSystem.Law
  testable : VerticalSystem.TestableAPI
  observe : VerticalSystem.ObserveAPI
  algebra : DigitLaws
  packet : PacketAPI
  saveRect : RectangleSave
  activation : Activation
  pricing : Pricing
  run : RunPricing
  station : PF.StationTheorem
  source : PF.SourceTheorem
  license : PF.Wide.LicenseTheorem
  sensor : PF.Wide.SensorTheorem
  copying : CopyingTheorem
  digitPrice : DigitPriceTheorem

attribute [instance] Results.law Results.testable Results.observe Results.algebra
  Results.packet Results.saveRect Results.activation Results.pricing Results.run
  Results.station Results.source Results.license Results.sensor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP
