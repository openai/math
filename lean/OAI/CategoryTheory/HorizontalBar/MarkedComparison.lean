import OAI.CategoryTheory.HorizontalBar.TensorMarkings

/-!
Marked comparison squares of horizontal bars pull back along zigzags of equivalences and admit
external tensor products.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.Geometry.ExoticSphere.Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot
open OAI.Geometry.ExoticSphere.BigradedTrace OAI.Geometry.ExoticSphere.SlotAction
  OAI.Geometry.ExoticSphere.HorizontalDescent.TileDiagram
  OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.includeLeft
  Morita.includeRight

section
variable {X Y E X' Y' E' J : CategoryTheory.HorizontalBar.BarAlgebra}
    {D A B C V D' A' B' C' V' : Morita.DGAlgebra}
    [CategoryTheory.HorizontalBar.HasUniversalBars]

namespace CategoryTheory.HorizontalBar.ComparisonSquare

variable {x : AlgebraIso X' X} {y : AlgebraIso Y' Y} {e : AlgebraIso E' E}

lemma pull_cographClass (l : DerivedHom J X) (k : ZigzagIso x) :
    (cographClass l).restrictLeft (reverseMap x.hom) =
      (cographClass (l ≫ x.inv)).rename (evalOneIso x) := by
  have s := congrArg (fun r => r.restrictRight (l ≫ x.inv)) (unit_zigzagIso k)
  change (BimoduleClass.pull _ _ _).restrictRight _ = _ at s
  rw [restrictRight_pull, _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id,
      _root_.CategoryTheory.Category.comp_id, restrictRight_rename] at s
  rw [cographClass, BimoduleClass.commute]
  exact s

lemma pull_graphClass (r : DerivedHom J Y) (k : ZigzagIso y) :
    (HorizontalBar.graphClass r).restrictRight y.hom =
      (HorizontalBar.graphClass (r ≫ y.inv)).rename (evalOneIso y) := by
  have s :=
    graphClass.pull r (r ≫ y.inv) (𝟙 _) k
      (by rw [_root_.CategoryTheory.Category.id_comp, _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id])
  rwa [reverseMap_id, pull_right] at s

variable {f : DerivedHom X E} {g : DerivedHom Y E} {f' : DerivedHom X' E'} {g' : DerivedHom Y' E'}
    {l : DerivedHom J X} {r : DerivedHom J Y} {d : BimoduleClass X.rev Y D}
      {deck : DerivedHom D (E.obj 1)}

lemma pull_inlet (k : ZigzagIso e)
    (h : x.hom ≫ f = f' ≫ e.hom) (i : y.hom ≫ g = g' ≫ e.hom) :
    (restrictedRegular f g).pull (reverseMap x.hom) y.hom =
      (restrictedRegular f' g').rename (evalOneIso e) := by
  rw [restrictedRegular, pull_restrictRight, i, ←restrictRight_pull, graphClass.pull f f' _ k h,
      restrictRight_rename]
  rfl

lemma pull [RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
    (p : ComparisonSquare l r f g d deck)
    (kx : ZigzagIso x) (ky : ZigzagIso y) (ke : ZigzagIso e)
    (h : x.hom ≫ f = f' ≫ e.hom) (i : y.hom ≫ g = g' ≫ e.hom) :
    ComparisonSquare (l ≫ x.inv) (r ≫ y.inv) f' g'
      (d.pull (reverseMap x.hom) y.hom)
      (deck ≫ (evalOneIso e).inv) := by
  constructor
  · rw [←cancel_mono e.hom, _root_.CategoryTheory.Category.assoc, ←h,
        _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc,
      _root_.CategoryTheory.Category.assoc (r ≫ _), ←i, _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc, p.commute]
  · have s := p.isComposite.outside (reverseMap x.hom) y.hom
    rw [pull_cographClass l kx, pull_graphClass r ky] at s
    have s' := (s.pre_left (evalOneIso x).symm).pre_right (evalOneIso y).symm
    rw [rename_cancel, rename_cancel] at s'
    rw [left_pull, right_pull, evalOne_reverseMap]
    exact s'
  · have c := p.isClassMap.pull (reverseMap x.hom) y.hom
    rw [pull_inlet ke h i] at c
    exact c.comp (.back _ _)

end CategoryTheory.HorizontalBar.ComparisonSquare

structure CategoryTheory.HorizontalBar.MarkedComparisonSquare (f : DerivedHom X E)
    (g : DerivedHom Y E)
    (key : Morita.AlgebraMorphism A B) (c : Morita.AlgebraMorphism B C)
      (deck : Morita.AlgebraMorphism V C) where
  source : CategoryTheory.HorizontalBar.BarAlgebra
  left : DerivedHom source X
  right : DerivedHom source Y
  compositeObj : Morita.DGAlgebra
  bimoduleClass : CategoryTheory.HorizontalBar.BimoduleClass X.rev Y compositeObj
  map : DerivedHom compositeObj (E.obj 1)
  comparisonSquare : CategoryTheory.HorizontalBar.ComparisonSquare left right f g bimoduleClass map
  sourceMark : CategoryTheory.HorizontalBar.Marking (source.obj 1) A
  leftMark : CategoryTheory.HorizontalBar.Marking (X.obj 1) B
  rightMark : CategoryTheory.HorizontalBar.Marking (Y.obj 1) B
  upperMark : CategoryTheory.HorizontalBar.Marking (E.obj 1) C
  lowerMark : CategoryTheory.HorizontalBar.Marking (E.obj 1) C
  compositeMark : CategoryTheory.HorizontalBar.Marking compositeObj V
  denotes_left : CategoryTheory.HorizontalBar.DenotesUnder sourceMark leftMark (CategoryTheory.HorizontalBar.evalOne left) key
  denotes_right : CategoryTheory.HorizontalBar.DenotesUnder sourceMark rightMark (CategoryTheory.HorizontalBar.evalOne right) key
  denotes_north : CategoryTheory.HorizontalBar.DenotesUnder leftMark upperMark (CategoryTheory.HorizontalBar.evalOne f) c
  denotes_south : CategoryTheory.HorizontalBar.DenotesUnder rightMark lowerMark (CategoryTheory.HorizontalBar.evalOne g) c
  denotes_comparison : CategoryTheory.HorizontalBar.DenotesUnder compositeMark upperMark map deck

namespace CategoryTheory.HorizontalBar.MarkedComparisonSquare

variable {f : DerivedHom X E} {g : DerivedHom Y E} {f' : DerivedHom X' E'} {g' : DerivedHom Y' E'}
    {key : Morita.AlgebraMorphism A B} {c : Morita.AlgebraMorphism B C}
      {deck : Morita.AlgebraMorphism V C}
    {key' : Morita.AlgebraMorphism A' B'} {c' : Morita.AlgebraMorphism B' C'}
      {deck' : Morita.AlgebraMorphism V' C'}
variable (p : MarkedComparisonSquare f g key c deck)

omit [HasUniversalBars] in
lemma read_down {a : DerivedHom A D} {x : Marking A A'} {y : Marking D D'}
    {k : Morita.AlgebraMorphism A' D'}
    (h : DenotesUnder x y a k) (b : Marking B D) :
    DenotesUnder x (b.trans y) (a ≫ b.inv) k := by
  have e : (Iso.refl _).trans x = x := Iso.ext (_root_.CategoryTheory.Category.id_comp _)
  rw [←e]
  exact h.pre _ _
    (by rw [_root_.CategoryTheory.Category.assoc, Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id, Iso.refl_hom, _root_.CategoryTheory.Category.id_comp])

omit [HasUniversalBars] in
lemma evalOne_square {x : AlgebraIso X' X} {e : AlgebraIso E' E}
    (h : x.hom ≫ f = f' ≫ e.hom) :
    evalOne f' ≫ (evalOneIso e).hom = (evalOneIso x).hom ≫ evalOne f := by
  have := congrArg evalOne h.symm
  rwa [evalOne_comp, evalOne_comp] at this

def pre [RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
    {x : AlgebraIso X' X} {y : AlgebraIso Y' Y} {e : AlgebraIso E' E}
    (kx : ZigzagIso x) (ky : ZigzagIso y) (ke : ZigzagIso e)
    (h : x.hom ≫ f = f' ≫ e.hom)
    (i : y.hom ≫ g = g' ≫ e.hom) :
    MarkedComparisonSquare f' g' key c deck where
  source := p.source
  left := p.left ≫ x.inv
  right := p.right ≫ y.inv
  compositeObj := p.compositeObj
  bimoduleClass := p.bimoduleClass.pull (reverseMap x.hom) y.hom
  map := p.map ≫ (evalOneIso e).inv
  comparisonSquare := p.comparisonSquare.pull kx ky ke h i
  sourceMark := p.sourceMark
  leftMark := (evalOneIso x).trans p.leftMark
  rightMark := (evalOneIso y).trans p.rightMark

  upperMark := (evalOneIso e).trans p.upperMark
  lowerMark := (evalOneIso e).trans p.lowerMark
  compositeMark := p.compositeMark
  denotes_left := by rw [evalOne_comp]; exact read_down p.denotes_left (evalOneIso x)
  denotes_right := by rw [evalOne_comp]; exact read_down p.denotes_right (evalOneIso y)
  denotes_north := p.denotes_north.pre _ _ (evalOne_square h)
  denotes_south := p.denotes_south.pre _ _ (evalOne_square i)
  denotes_comparison := read_down p.denotes_comparison (evalOneIso e)

def last :
    MarkedComparisonSquare f g (key.prod Morita.scalarAlgebra.identity)
      (c.prod Morita.scalarAlgebra.identity) (deck.prod Morita.scalarAlgebra.identity) where
  source := p.source
  left := p.left
  right := p.right
  compositeObj := p.compositeObj
  bimoduleClass := p.bimoduleClass
  map := p.map
  comparisonSquare := p.comparisonSquare
  sourceMark := p.sourceMark.last
  leftMark := p.leftMark.last
  rightMark := p.rightMark.last
  upperMark := p.upperMark.last
  lowerMark := p.lowerMark.last
  compositeMark := p.compositeMark.last
  denotes_left := p.denotes_left.last
  denotes_right := p.denotes_right.last
  denotes_north := p.denotes_north.last
  denotes_south := p.denotes_south.last
  denotes_comparison := p.denotes_comparison.last

omit [HasUniversalBars] in
lemma evalOne_product (a : DerivedHom X Y) (b : DerivedHom X' Y') :
    evalOne (tensorAlgHom a b) = DerivedHom.tensor (evalOne a) (evalOne b) :=
  evalOne_tensor ..

def extTensor (q : MarkedComparisonSquare f' g' key' c' deck') :
    MarkedComparisonSquare (tensorAlgHom f f') (tensorAlgHom g g')
      (key.prod key') (c.prod c') (deck.prod deck') where
  source := p.source ⊗ q.source
  left := tensorAlgHom p.left q.left
  right := tensorAlgHom p.right q.right
  compositeObj := p.compositeObj ⊗ q.compositeObj
  bimoduleClass := p.bimoduleClass.extTensor q.bimoduleClass
  map := DerivedHom.tensor p.map q.map
  comparisonSquare := p.comparisonSquare.extTensor q.comparisonSquare

  sourceMark := p.sourceMark.pair q.sourceMark
  leftMark := p.leftMark.pair q.leftMark
  rightMark := p.rightMark.pair q.rightMark
  upperMark := p.upperMark.pair q.upperMark
  lowerMark := p.lowerMark.pair q.lowerMark
  compositeMark := p.compositeMark.pair q.compositeMark
  denotes_left := by rw [evalOne_product]; exact p.denotes_left.extTensor q.denotes_left
  denotes_right := by rw [evalOne_product]; exact p.denotes_right.extTensor q.denotes_right
  denotes_north := by rw [evalOne_product]; exact p.denotes_north.extTensor q.denotes_north
  denotes_south := by rw [evalOne_product]; exact p.denotes_south.extTensor q.denotes_south
  denotes_comparison := p.denotes_comparison.extTensor q.denotes_comparison

end CategoryTheory.HorizontalBar.MarkedComparisonSquare
end

end

end OAI
