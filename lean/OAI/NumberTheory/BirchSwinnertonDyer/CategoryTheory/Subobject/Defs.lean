module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SubobjectComplete

/-!
# Shorthand operations on subobjects
-/

@[expose] public section

noncomputable section

universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Forward image. -/
def push (f : X ⟶ Y) (S : Subobject X) : Subobject Y :=
  imageSubobject (S.arrow ≫ f)

/-- Inverse image. -/
def pull (f : X ⟶ Y) (S : Subobject Y) : Subobject X :=
  (Subobject.pullback f).obj S

/-- Quotient by a subobject. -/
abbrev quot (S : Subobject X) : C := cokernel S.arrow

/-- Quotient projection. -/
abbrev proj (S : Subobject X) : X ⟶ S.quot := cokernel.π S.arrow

/-- Subobject obtained by applying a functor and taking image. -/
def fmap (F : C ⥤ D) (S : Subobject X) : Subobject (F.obj X) :=
  imageSubobject (F.map S.arrow)

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
