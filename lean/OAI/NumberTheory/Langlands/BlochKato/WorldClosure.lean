module

public import OAI.NumberTheory.Langlands.BlochKato.HaveWorld.Factory
import OAI.NumberTheory.Langlands.BlochKato.WorldBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.Wire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.AmpClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet Arith FundamentalCurve

public theorem haveWorld : HaveWorld := by
  exact @haveWorld_aux HaveRestoration.proved HaveCanSpec.proved EvalSimplex.proved
    haveGroupingKit HaveTiltTrick.proved haveHorizonFrob HaveTapeWire.proved
    EpochAmplification.proved megaTheory Port.observe energization stabilization
    HaveTapeTransfer.proved modesTheory HaveAtlas.proved

end OAI.NumberTheory.Langlands.BlochKato
