import OAI.CategoryTheory.DG.DGCat.Rotation
import OAI.Geometry.Skein.Collar.EndpointTransport
import OAI.Geometry.Skein.Collar.ReflectedEmbeddings

/-!
Reflection on the collar grammar induces an equivalence on normalized diagrams.
-/

/-! Working with the normalized panel reflection. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing
open OAI.CategoryTheory.DG.DGCat

abbrev minus_preservesCuts (h : PhaseMode) : PreservesCuts (minus h).functor :=
  (minus h).preservesSlots.toPreservesCuts

variable {h : PhaseMode}

abbrev Reflection (X : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :=
  (minus_preservesCuts h).oppositePull.obj X ≅ X

namespace Reflection

variable {X Y : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

/-- Compatible arrow. -/
def Keeps (x : Reflection X) (y : Reflection Y) (f : X ⟶ Y) : Prop :=
  x.hom ≫ f = (minus_preservesCuts h).oppositePull.map f ≫ y.hom

variable {a b : BoundaryColor h}

def reflectionEquiv (x : Reflection X) (p : UnaryEmbedding a b.minus) :
    X.obj ctx⟦a⟧ ⟶ opp.obj (X.obj ctx⟦b⟧) :=
  DGCat.rotate (opp.map (p.liftToClasses X) ≫ x.hom.app ctx⟦b⟧)

theorem Keeps.app {x : Reflection X} {y : Reflection Y} {f : X ⟶ Y}
    (w : x.Keeps y f) (c) :
    x.hom.app c ≫ f.app c =
      opp.map (f.app ((minus h).functor.obj c)) ≫ y.hom.app c :=
  congrArg (fun z => SplitDiagram.Hom.app z c) w

end Reflection

end

end OAI.Geometry.Skein.Collar
