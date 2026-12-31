module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Voyage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BuildVoyage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.StrongMovesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PortProof
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.LMS.HullClosure
import OAI.NumberTheory.Langlands.LMS.ClosedClosure
import OAI.NumberTheory.Langlands.LMS.MaxClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongTestAPI.StrongTestClosure

/-! Closure step shared by both Q:realize and its specialization-only variant. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Geometry.Langlands

attribute [local instance]
  recognitionAPI LMS.hullTheory LMS.haveClosed LMS.haveMax LMS.jTheory Linearize.linearizeAPI
  Arith.LimitsAPI.proved Arith.DiagonalAPI.proved Arith.wireLiftAPI Arith.StrongTestAPI.proved
  strongMoves port buildVoyage

public theorem voyageOverAPI : VoyageOverAPI := by
  exact overVoyage
