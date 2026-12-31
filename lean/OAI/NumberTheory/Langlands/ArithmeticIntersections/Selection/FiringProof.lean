module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.EN.ReplicationAPI
public import OAI.NumberTheory.Langlands.EN.RepSwapAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wedgwood
import OAI.NumberTheory.Langlands.BisqueSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Aiming
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceReady

/-! # Selection from local inputs -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith EN

variable [LMS.JTheory.{0}] [ReplicationResults] [RepSwapResults] [Equipment]

/-- Local selection, given the general LMS, replication and
arithmetic stock inputs at B. -/
theorem select_stage {K : LabelKit} {o : Loom K} {B : Base}
    [HaveSun] [Full B.R] [Ambient B.R] [Stock B.R]
    (S : Stage B o) (h : S.Valid) : ∃ D : Draft S, D.Valid := by
  have := h.ready
  have := h.good
  have a : S.Aiming := fun {_ _} _ {_} => Run.aligned
  exact ⟨_, h.spans.valid h a (h.kiln.mirror o.grid) h.rate⟩

theorem of_firing
    (inputs : ∀ [HaveSun] (B : Base) [B.Valid], Ambient B.R ∧ Stock B.R) :
    Theory where
  select {_ _ B} _ _ := by
    obtain ⟨_, _⟩ := inputs B
    exact select_stage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
