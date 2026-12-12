import OAI.CategoryTheory.DG.DGModule.Restriction
import OAI.CategoryTheory.DG.GraphBaseChange.GraphSquares

/-!
The bar map of a square compares the two composites of graph bimodules.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory GraphBaseChange

class BarBaseChange : Prop where
  test {A B C D : DG.DGCat} {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : s ≫ i = t ≫ j) : (barMap h).QuasiIso ↔ BeckChevalley s t i j

variable [BarBaseChange]
variable {A B C D : DG.DGCat} {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

lemma GraphBaseChange.barMap_quasi_iff_bc (h : s ≫ i = t ≫ j) :
    (barMap h).QuasiIso ↔ BeckChevalley s t i j :=
  BarBaseChange.test h

lemma BeckChevalley.barMap_quasi (w : BeckChevalley s t i j) : (barMap w.sq.w).QuasiIso :=
  (BarBaseChange.test _).mpr w

end

end OAI.CategoryTheory.DG
