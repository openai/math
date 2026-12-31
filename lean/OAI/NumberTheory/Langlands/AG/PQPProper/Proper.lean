module

public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Separated

/-! # More lemmas on proper maps between charted spaces -/

public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChartedAPI k] {X Y Z : Space k}
variable {f : X ⟶ Y} {g : Y ⟶ Z}

namespace PQPProper

lemma of_comp (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (h : PQPProper (f ≫ g)) (hg : Separated g) : PQPProper f := by
  have hg' := of_closedImm hx (hx.pb hy hz (f ≫ g) g) (hg.graph rfl)
  exact hg'.comp (h.base (pb.isPullback _ g))

end PQPProper

end OAI.NumberTheory.Langlands.AG
