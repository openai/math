import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.Denominators
import OAI.CategoryTheory.DG.SplitDiagram

/-!
An algebra inherits its denominators and localization property through the associated one-object DG
category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-- Homogeneous denominators for algebras. -/
abbrev AlgebraDenominators (A : Morita.DGAlgebra) :=
  Denominators (Morita.DGAlgebra.asCategory.obj A)

/-- Derived single-object inclusion. -/
def hoAlgebraInclusion : HoAction Morita.DGAlgebra.asCategory.obj := homotopical_asDgCat.hoAction

variable {A B : Morita.DGAlgebra}

theorem hoAlgebraInclusion_ho (f : A ⟶ B) :
    hoAlgebraInclusion (ho f) = ho (Morita.DGAlgebra.asCategory.map f) :=
  homotopical_asDgCat.map_ho _

def InvertsAlg (S : AlgebraDenominators A) (d : DerivedHom A B) : Prop :=
  InvertsDerived S (hoAlgebraInclusion d)

def LocalizesAlg (S : AlgebraDenominators A) (d : DerivedHom A B) : Prop :=
  Localizes S (hoAlgebraInclusion d)

theorem LocalizesAlg.inverts {S : AlgebraDenominators A} {d : DerivedHom A B}
    (h : LocalizesAlg S d) : InvertsAlg S d :=
  Localizes.inverts h

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

namespace SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J]

/-- Algebra `SplitDiagram` admits interpolation. -/
structure AdmitsAlgLoc (X : SplitDiagram J Morita.DGAlgebra)
    (S : ∀ x, AlgebraDenominators (X.obj x)) :
    Prop where
  blank {x} (hx : IsEmpty (Slot x)) : ∀ s ∈ S x, s.Invertible
  active {x y} {f : x ⟶ y} (hf : Active f) :
    ∃ (A : Morita.DGAlgebra) (g : X.obj y ⟶ A), LocalizesAlg (S y) (ho g) ∧
      InvertsAlg (S x) (ho (X.map hf ≫ g))
  split {x a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    ∃ (A B : Morita.DGAlgebra) (g : X.obj a ⟶ A) (h : X.obj b ⟶ B),
      LocalizesAlg (S a) (ho g) ∧ LocalizesAlg (S b) (ho h) ∧
      LocalizesAlg (S x) (ho (X.split c ≫ (g ⊗ₘ h)))

end SplitDiagram

end

end OAI.CategoryTheory.DG
