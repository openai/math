import OAI.Algebra.BigradedComplex.DGAlgebra
import OAI.CategoryTheory.BigradedDG.Bar

/-!
A bigraded differential algebra defines a DG semicategory with one object and multiplication as
composition.
-/

/-!
## Sewing over a `Subspaces` DG algebra

One-object seam and unital modules. Marked classes match.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace OneObject
variable {B M N P : Type} [Ring B] [_root_.Algebra ℂ B] [AddCommGroup M] [Module ℂ M]
 [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable (V : DGAlgebra ℂ B)

abbrev cylinder : Cochain := Cochain.bundle V.toComplex

def mul : Pairing (cylinder V) (cylinder V) (cylinder V) where
  e := LinearMap.mul ℂ B
  deg _ _ _ _ hx hy := V.mul_mem hx hy
  diff _ _ hx := V.leibniz hx

def index : Semicategory where
  Obj := Unit
  homComplex _ _ := cylinder V
  comp _ _ _ := mul V
  assoc' z y x := ((mul_assoc (G := B)) z y x).symm

end OneObject

end

end OAI.CategoryTheory.BigradedDG
