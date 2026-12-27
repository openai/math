module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# First cohomology at a folio

Companion to `Folio.val`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P2
open SharedCat

variable (I : Type*) [LinearOrder I] [Finite I]
  (C : Type*) [Category* C] [Abelian C]

/-- First cohomology of the chart Čech complex. -/
def firstCo : (Chart I ⥤ C) ⥤ C :=
  (cech I).cochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ 1

instance : (firstCo I C).Additive := by unfold firstCo; infer_instance

namespace Folio

variable {I C} {T : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {x y z : Folio T}

/-- First cohomology. -/
abbrev h1 (x : Folio T) (X : Sh I T C) :=
  (firstCo I C).obj (x.page X)

def hres (X : Sh I T C) (h : x ≤ y) : x.h1 X ⟶ y.h1 X :=
  (firstCo I C).map (sends X h).fwd

variable (X : Sh I T C)

@[simp] lemma hres_self (x : Folio T) : hres X (le_refl x) = 𝟙 _ := by simp [hres]

@[reassoc]
lemma hres_comp (h : x ≤ y) (k : y ≤ z) :
    hres X h ≫ hres X k = hres X (h.trans k) := by
  rw [hres,hres,← Functor.map_comp,Sends.fwd_comp]; rfl

end Folio
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
