module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltSeqClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamilyAPI.DiagonalFamilyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

theorem escapeAPI : EscapeAPI := by
  have := Spectator.modelAPI
  have := HaveTiltTrick.proved
  have := HaveTiltSeq.proved
  have := LimitsAPI.proved
  have := DiagonalFamilyAPI.proved
  exact escape_proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
