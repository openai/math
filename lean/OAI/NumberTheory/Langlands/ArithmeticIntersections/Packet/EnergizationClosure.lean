module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CertificationVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.InterpolationClosure

/-!
# Zeroth-height price, energized
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem certification : Certification := by
  have := Law.theory.{0}
  have := recoveryTheory.{0}
  have := tailTheory
  have := satTheory
  have := sectionTheory
  have := detection
  have := stabilization
  exact certifyVia

theorem energization : Energization := by
  have := certification
  exact Certification.energization

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
