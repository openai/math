module

public import OAI.NumberTheory.BSD.C05.Var.Call.Draft
public import OAI.NumberTheory.BSD.C05.Var.Call.Euler
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
public import OAI.NumberTheory.BSD.C05.Energy.EI

@[expose] public section

namespace OAI.NumberTheory.BSD.C05.Variation
open Paints

/-- Closure of the presentation matrix degree, satisfying EI at
the canvas Euler form. -/
structure Canvas.Closure {P : Paint} (C : Canvas P) where
  D : MatrixDegree P C.L
  close : C.draft.IsClose D
  ei : D.EI C.euler

class CanvasTheory : Prop where
  exists_closure {P : Paint} (C : Canvas.{1} P) :
    C.Drop → C.Tilt → (∀ i, P.k i = 1) → Nonempty C.Closure

end OAI.NumberTheory.BSD.C05.Variation
