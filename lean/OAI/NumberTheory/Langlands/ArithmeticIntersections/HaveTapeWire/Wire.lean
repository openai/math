module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WireAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.WireReady
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.WireClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

public theorem HaveTapeWire.proved : HaveTapeWire := by
  have := EvalSimplex.proved
  have := EvalRank.proved
  have := HaveTapeRank.proved
  constructor
  intro R S _ P Q L t G _ _ _ _ _ _ _ _ l m m' r h hr hm' w hw
  obtain ⟨ready,tiny⟩ := h.wire_ready r hw
  apply ready.wide tiny
  refine Tape.Label.wire_close hr hm' ?_ h hw
  intro p hp k e D _ f g sp X Y
  have sq := hm'.places.spec hp
  have sp' := h.tape.places.spec (h.subset (hr.subset hp))
  have transport (f : Profile G) :
      k.windowCut (neg_add_cancel D) (zero_add 0) (t.T w) (l.spKernel p w (-D) 0 f) =
      sp ((l.wire r w).slot f) := by
    unfold Tape.Label.spKernel PrimePlaces.sp
    rw [sp'.agree (k.specBack_good (Q.spec p)) _ _
      (h.separation.visible_kernel h.label h.tape hw.le _)]
    exact k.windowCut_specBack _ _ _ _ _
  rw [← (k.eval e).gap_eq (Place.isLocal_reduce ..)]
  dsimp only [X,Y]
  rw [← transport,← transport]
  exact (k.matches_eval e).gap_windowCut ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections
