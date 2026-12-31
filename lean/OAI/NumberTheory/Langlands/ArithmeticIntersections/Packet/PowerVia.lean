module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TinyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bloom.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Via
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakEnergyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Closing power relative to sparse recovery & weak→strong input
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem tinyBumpsVia [SlotRecovery] : TinyBumps := by
  have := zoomExists
  have := zoomGeometry
  have := secantTheory
  have := divisorTheory
  have := gainTheory
  have := stabilization
  have := satTheory
  exact tinyVia

theorem powerVia [SlotRecovery] [Bloom] : WeakEnergy := by
  have := tinyBumpsVia
  have := certification
  exact weakEnergy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
