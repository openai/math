module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MeterMotion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.HeatCash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FundDigit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.LightQuiet
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Rack.MarkGeoClosure
import OAI.NumberTheory.Langlands.Rack.DebtClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.Digit.RowClosure

/-! # Closure: meter motion and ordinary quietude -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

attribute [local instance] Digit.rowAPI Rack.natTransferWorks mkGraphDebt Rack.debtAPI
attribute [local instance] Rack.markGeoAPI Rack.deleteAPI

theorem posMotionAPI : PosMotionAPI := by
  exact mkPosMotionAPI LMS.convolutionAPI

theorem fullMeterMotion : MeterMotion := by
  have := posMotionAPI
  exact meterMotion

theorem fullLightsAPI : LightsAPI := by
  exact lightsAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
