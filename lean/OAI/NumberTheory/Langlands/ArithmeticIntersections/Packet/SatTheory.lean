module

public import OAI.NumberTheory.Langlands.PacketSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceConst
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL

/-!
# Saturation theorem interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- A space ultraproduct is saturated; taking constants preserves saturation. -/
class SatTheory : Prop where
  of_ul {I : Type} {U : UFrame I} [U.CI] {S : I → Space} {T : Space}
    (Q : Space.UL U S T) :
    GaugeSat T (Set.range Q.gauge)
  of_const {S : Space} {H : Set S.Gauge} (hs : GaugeSat S H) (hc : H.Countable) :
    Sat (S.const H).space

variable [SatTheory]

theorem Space.UL.gaugeSat {I : Type} {U : UFrame I} [U.CI] {S : I → Space} {T : Space}
    (Q : Space.UL U S T) :
    GaugeSat T (Set.range Q.gauge) :=
  SatTheory.of_ul Q

theorem GaugeSat.const {S : Space} {H : Set S.Gauge} (hs : GaugeSat S H)
    (hc : H.Countable) :
    Sat (S.const H).space :=
  SatTheory.of_const hs hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
