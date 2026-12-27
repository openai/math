module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.MarkImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Mark

/-! Mark accessor -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Canvas.Paint

open Rect

lemma mark_dot {p : Cfg} [fl : Flooring p] {M : Type} {C : Type*} [Category* C] [Abelian C]
    (X : Paint p M ∅ C) (m : M) (i : ℝ) :
    X.mark m i = X.dot m i := by
  rfl

end BSD.P4.Canvas.Paint

end OAI.NumberTheory.BirchSwinnertonDyer
