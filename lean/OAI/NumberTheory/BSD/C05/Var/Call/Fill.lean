module

import OAI.NumberTheory.BSD.C05.Var.Call.Finish
public import OAI.NumberTheory.BSD.C05.Var.Call.Closure
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API

/-!
# Assembling closure with EI

Two-endpoint variation supplies the inequalities
`draft_good` (on presentations) and `stairs` (given a closure).
Here use the closure and chain criteria.
-/

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

public theorem canvasTheory [DraftAPI] [GradeTheory] : CanvasTheory where
  exists_closure C hd ht hk := by
    have h := (Canvas.draft_good hd ht hk).isClose
    have hf : C.draft.close.Finite := fun _ => Canvas.closed_finite hd ht hk h
    exact ⟨⟨_, h, (Canvas.stairs hd ht hk h).ei h.closed hf C.euler_symm⟩⟩

end OAI.NumberTheory.BSD.C05.Variation
