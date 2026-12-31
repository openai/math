module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.FiringProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wedgwood
import OAI.NumberTheory.Langlands.BisqueSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Aiming
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceReady

/-! # Retain the spanning property used in `FiringProof` -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith EN

variable [LMS.JTheory.{0}] [ReplicationResults] [RepSwapResults] [Equipment]

theorem criterion_of_firing
    (inputs : ∀ [HaveSun] (B : Base) [B.Valid], Ambient B.R ∧ Stock B.R) :
    Criterion where
  select {_ _ B} _ _ S h := by
    obtain ⟨_, _⟩ := inputs B
    have := h.ready
    have := h.good
    have a : S.Aiming := fun {_ _} _ {_} => Run.aligned
    exact ⟨_, h.spans.valid h a (h.kiln.mirror _) h.rate, h.spans⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
