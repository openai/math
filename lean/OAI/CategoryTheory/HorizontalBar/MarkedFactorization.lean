import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.Geometry.ExoticSphere.BigradedTrace.ActionComparison
import OAI.Geometry.ExoticSphere.FilteredComparisons

/-!
A marked square is resolved by a base change square followed by a map at the target corner.
-/

namespace OAI

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule

namespace CategoryTheory.HorizontalBar

variable {A B C D : BigradedDG.Morita.DGAlgebra}

structure BaseChangeFactorization where
  source : ArrowDiagram BigradedDG.Morita.DGAlgebra
  target : ArrowDiagram BigradedDG.Morita.DGAlgebra
  middle : BigradedDG.Morita.DGAlgebra
  first : target.obj 0 ⟶ middle
  lift : source ⟶ arrowDiagram first
  bc : TwoSidedBaseChange (ArrowDiagram.comm lift)
  second : middle ⟶ target.obj 1
  fac : first ≫ second = target.run

def BaseChangeFactorization.desc (s : BaseChangeFactorization) : arrowDiagram s.first ⟶ s.target :=
  ArrowDiagram.homMk (𝟙 _) s.second (s.fac.trans (Category.id_comp _).symm)

def BaseChangeFactorization.square (s : BaseChangeFactorization) : s.source ⟶ s.target :=
  s.lift ≫ s.desc

variable {L V : ArrowDiagram BigradedDG.Morita.DGAlgebra}

/-- A resolution of the square d by two steps as displayed. -/
structure MarkedFactorization
    (d : DerivedHom L V)
    (e : Ho.of (V.obj 0) ≅ Ho.of A)
    (e' : Ho.of (V.obj 1) ≅ Ho.of D)
    (rise : BigradedDG.Morita.AlgebraMorphism A B) (hike : BigradedDG.Morita.AlgebraMorphism B
        D) where
  factorization : BaseChangeFactorization
  side : ArrowIso (ho factorization.square) d
  marking : Ho.of factorization.middle ≅ Ho.of B
  denotes_first : Represents (e.inv ≫ hoEval 0 side.right.inv ≫ ho factorization.first ≫ marking.hom) rise
  denotes_second : Represents (marking.inv ≫ ho factorization.second ≫ hoEval 1 side.right.hom ≫ e'.hom) hike

end CategoryTheory.HorizontalBar

namespace Geometry.ExoticSphere.BigradedTrace
open OAI.Algebra.BigradedComplex
open SlotAction

namespace DiagramMap
variable {A B : HandleColors → CategoryTheory.BigradedDG.Morita.DGAlgebra} {x : LabeledDiagram A}
  {y : LabeledDiagram B} (f : DiagramMap x y)

def componentArrow (c : TermContext HandleColors) : ArrowDiagram CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  arrowDiagram (f.f.app c)

def actionSquare {a b : TermContext HandleColors} {p : a ⟶ b} (hp : Active p) :
    f.componentArrow a ⟶ f.componentArrow b :=
  ArrowDiagram.homMk (x.diagram.map hp) (y.diagram.map hp) (f.f.natural hp).symm

def joint (i) (hi : i.val < 6) :
    f.componentArrow (Joint.ctx i) ⟶ f.componentArrow ctx⟦.vertex i hi⟧ :=
  f.actionSquare (Joint.active i hi)

end DiagramMap

namespace ActionComparison
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar JetBounds

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {R : PhasedCategories} {m : AnnularWords.Models}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd m R) ()}
variable {F : CollarData H b pin P}
variable {j : SlotEstimate F.annular.algebra} {d : InvertFirstJet j}
  {l : CategoryTheory.BigradedDG.Morita.JetLocalizations}
variable {g : VertexCharts F j l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : AxisComparison.CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w} (p : ActionComparison t)

/-- The joint classical-to-actual square, to resolve in the saddle. -/
def square (i) (hi : i.val < 6) :
    DerivedHom (p.map.componentArrow (Joint.ctx i)) (p.map.componentArrow ctx⟦.vertex i hi⟧) :=
  ho (p.map.joint i hi)

abbrev Saddles (path : AxisComparison.AxisComparisons s) :=
  ∀ i hi,
    CategoryTheory.HorizontalBar.MarkedFactorization (p.square i hi)
      (@asIso _ _ _ _ _ (p.classic.iso (.vertex i hi)))
      (@asIso _ _ _ _ _ (p.actual.iso (.vertex i hi)))
      (path i hi).enhance
      (path i hi).comparison

end ActionComparison
end Geometry.ExoticSphere.BigradedTrace

end

end OAI
