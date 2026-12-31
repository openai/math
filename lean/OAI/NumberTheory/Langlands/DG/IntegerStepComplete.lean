module

public import OAI.NumberTheory.Langlands.DG.Db.IntegerStep
public import OAI.NumberTheory.Langlands.DG.Db.IntegerProjective
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Completeness of the integer price at a semisimple step

All coefficient statements rely on `Db.Law`, `BUP.Law`, etc.
-/

public section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory

/-- Completeness descends along a showing equivalence. -/
theorem DMap.Shows.reflect_complete
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat} {F : C ⟶ D}
    [F.h.IsEquivalence] {r : ℝ} (h : F.Shows P Q r) (c : Q.Complete) :
    P.Complete :=
  h.display'.complete (c.scale (inv_pos.mpr h.pos) _)

namespace Db

variable [Law] {I : Type} (U : UFrame I) (A : I → Ac.{0})
  [∀ i, QLinear (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [U.CI] [BUP.Law] [Serre.Available.{0}]

theorem price_step_complete (p : ∀ (i) (X : A i), Lifts X) :
    (price (U.ranked A).cat).Complete := by
  let := (step_integral U A).iMeasured
  obtain ⟨F,h⟩ := realize (step_scales U A).exact
  have := equiv_split (step_split U A (fun i => split (p i))) (step_equiv U A) h
  have := Functor.isEquivalence_of_iso (DMap.hMk F).symm
  exact (shows_realize (step_integral U A) (step_scales U A) one_pos h).reflect_complete
    (step_complete U A)

end Db
end OAI.NumberTheory.Langlands.DG
