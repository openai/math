import OAI.CategoryTheory.DG.DGCat.Rotation
import OAI.CategoryTheory.DG.DiagramDecomposition
import OAI.CategoryTheory.DG.PointedCospans

/-!
A cospan of path diagrams pairs the positive and negative projections into a natural comparison of
doubled diagrams.
-/

namespace OAI.CategoryTheory.DG.PathColor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory _root_.OAI.CategoryTheory.DG.DGCat

variable {V W : Type} {j : V → W}
variable {X T : Diagram V} {X' T' : Diagram W}

abbrev reflected (V : Type) : Diagram V ⥤ Diagram V :=
  (reverse_preservesSlots V).toPreservesCuts.oppositePull

abbrev positive (X : Diagram V) := (plus V).realize X

abbrev negative (X : Diagram V) := (minus V).realize X

abbrev doubled (X : Diagram V) := (double V).realize X

/-- Comparison on the second factor. -/
def opComparison (l : (reflected V).obj X ⟶ T) :
    (negative X).Hom (positive T).op :=
  AlgebraDiagram.Map.rotate (A := negative X) ((plus V).morphism l)

def diagonalComparison (l : (reflected V).obj X ⟶ T) (r : X ⟶ T) :
    (doubled X).Hom ((positive T).tensor (positive T).op) :=
  ((unpair V).realize X).comp (((plus V).morphism r).tensor (opComparison l))

lemma unpair_natural (f : DiagramMap j X X') (x : VertexString V) :
    f.doubled.app x ≫ ((unpair W).realize X').app (x.relabel j) =
      ((unpair V).realize X).app x ≫ (f.positive.app x ⊗ₘ f.negative.app x) :=
  f.split (change_toPlus j x) (change_toMinus j x) _ _

/-- Compatibility square conditions on cospans, including negative leg. -/
structure DiagonalComparisonSquare (l : (reflected V).obj X ⟶ T) (r : X ⟶ T)
    (l' : (reflected W).obj X' ⟶ T') (r' : X' ⟶ T')
    (f : DiagramMap j X X') (g : DiagramMap j T T') : Prop where
  pos (a) : r.app a ≫ g.app a = f.app a ≫ r'.app ((change j).obj a)
  neg (a) : l.app a ≫ g.app a =
    opp.map (f.app ((reverse V).obj a)) ≫ l'.app ((change j).obj a)

namespace DiagonalComparisonSquare

variable {l : (reflected V).obj X ⟶ T} {r : X ⟶ T}
    {l' : (reflected W).obj X' ⟶ T'} {r' : X' ⟶ T'}
    {f : DiagramMap j X X'} {g : DiagramMap j T T'} (q : DiagonalComparisonSquare l r l' r' f g)
include q

lemma positive (x : VertexString V) :
    ((plus V).morphism r).app x ≫ g.positive.app x =
      f.positive.app x ≫ ((plus W).morphism r').app (x.relabel j) :=
  q.pos _

lemma negative (x : VertexString V) :
    (opComparison l).app x ≫ g.positive.op.app x =
      f.negative.app x ≫ (opComparison l').app (x.relabel j) :=
  (rotate_sq (q.neg _).symm).symm

lemma diagonalComparison_natural :
    (diagonalComparison l r).comp (g.positive.tensor g.positive.op) = f.doubled.comp
      (diagonalComparison l' r') := by
  refine AlgebraDiagram.Map.ext (funext fun x => ?_)
  change (((unpair V).realize X).app x ≫ (((plus V).morphism r).app x ⊗ₘ
      (opComparison l).app x)) ≫ (g.positive.app x ⊗ₘ g.positive.op.app x) = _
  erw [assoc, tensorHom_comp_tensorHom, q.positive, q.negative,
    ← tensorHom_comp_tensorHom, ← assoc, ← unpair_natural]
  rfl

end DiagonalComparisonSquare

end

end OAI.CategoryTheory.DG.PathColor
