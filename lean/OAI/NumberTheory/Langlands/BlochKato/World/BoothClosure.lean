module

public import OAI.NumberTheory.Langlands.BlochKato.World.BoothTheory
import OAI.NumberTheory.Langlands.BlochKato.BoothConstruction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FaceTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPriceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure
import OAI.NumberTheory.Langlands.BlochKato.Square.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open FundamentalCurve

open ArithmeticIntersections Packet Arith

theorem boothTheory : BoothTheory := by
  have := EvalSimplex.proved
  have := EvalRank.proved
  have := EvalMPAPI.proved
  have := HaveTiltTrick.proved
  have := Port.observe
  have := SpCylAPI.proved
  have := EvalPointKit.proved
  have := stabilization
  have := satTheory
  have := zoomExists
  have := zoomGeometry
  have := faceTheory
  have := divisorTheory
  have := columnLaw
  have := Square.studioTheory
  exact theory

end OAI.NumberTheory.Langlands.BlochKato.World
