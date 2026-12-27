module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheetsImpl.SheetsImpl

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k] {r : k →+* ℂ}
variable {X Y E L : QP k} {f : X ⟶ E} {e : E.space.pt r}
variable {p : Y ⟶ L} {j : L ⟶ E} {i : Y ⟶ X}

/-- If over an open `L` missing the marked point a curve-to-curve map
is finite, and E is preconnected, then on some split tester of `L` the push pulls to
the sum of pulls by the sheets. (Take a frame cover of a further open
over which finite étale.) -/
theorem Scene.Feeds.exists_testSheets
    (h : (X.scene r).Feeds (E.scene r) 0 e (f.pt r))
    (sq : QP.PB i p f j) (oj : IsOpenImmersion j.hom.scheme.left)
    (miss : e ∉ Set.range (j.pt r))
    (hp : IsFinite p.hom.scheme.left)
    (conn : PreconnectedSpace (E.space.pt r)) :
    ∃ (W : QP k) (o : W ⟶ L) (I : Type) (_ : Fintype I) (y : I → (W ⟶ Y)),
      QP.TestSheets r p o y ∧
      ∀ (a : Betti (X.space.pt r) ℚ), (Betti (X.space.pt r) ℚ).Deg 1 a →
        bPull (o.hom.continuous_app r) ℚ
          (bPull (j.hom.continuous_app r) ℚ (h.pour ℚ a)) =
        ∑ n : I, bPull ((y n).hom.continuous_app r) ℚ
          (bPull (i.hom.continuous_app r) ℚ a) := by
  exact SheetsImpl.exists_testSheets h sq oj miss hp conn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
