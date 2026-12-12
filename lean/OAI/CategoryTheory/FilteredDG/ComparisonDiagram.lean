import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.CategoryTheory.FilteredDG.IndexedMonoidalFunctors

/-!
A pair of filtered diagrams with compatible intermediate grading determines a comparison from the
final weight-zero diagram to the initial total diagram.
-/

namespace OAI.CategoryTheory.FilteredDG.FilteredCat

noncomputable section

open DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

open DG.SplitDiagram

variable (J : Type) [SmallCategory J] [HasProjections J]

structure ComparisonDiagram where
  first : SplitDiagram J (FilteredCat .filtered)
  second : SplitDiagram J (FilteredCat .gradedFiltered)
  firstComparison : DerivedHom (postObj firstGr first) (postObj (collapse .gradedFiltered) second)
  [iso_firstComparison : IsIso firstComparison]

attribute [instance] ComparisonDiagram.iso_firstComparison

variable {J} {c d : GradingBounds} {u : Weight}

abbrev zeroIncl (c : GradingBounds) : zeroPiece c ⟶ total c :=
  (HomSubcategory.zeroPiece c).incl

lemma zeroIncl_isMonoidal : NatTrans.IsMonoidal (zeroIncl c) := zeroPiece_isMonoidal

attribute [local instance] zeroIncl_isMonoidal zeroToCollapse_isMonoidal leadZero_isMonoidal

def zeroInclusion [c.AddClosed] (X : SplitDiagram J (FilteredCat c)) :
    postObj (zeroPiece c) X ⟶ postObj (total c) X :=
  postNat (zeroIncl c) X

def collapseMap (X : SplitDiagram J (FilteredCat c)) :
    postObj (zeroPiece c) X ⟶ postObj (weightZero _) (postObj (collapse c) X) :=
  postNatComp (zeroToCollapse c) X

section
variable [GradingBounds.UnboundedOrZero c.cutoff] [c.TensorCompatible d] (m : ShiftAllowed c d u)

def leadMap (X : SplitDiagram J (FilteredCat c)) :
    postObj (zeroPiece c) X ⟶ postObj (weightZero d) (postObj (grading c d u m) X) :=
  postNatComp (leadZero m) X

lemma weakEq_leadMap (h : u ≠ 0) (X : SplitDiagram J (FilteredCat c)) : WeakEq (leadMap m X) :=
  fun _ => @WeakEq.iso _ _ _ _ _ _ (iso_leadZero m h _)

end

namespace ComparisonDiagram

variable (R : ComparisonDiagram J)

abbrev secondGraded := postObj secondGr R.second

abbrev weightZeroDiagram := postObj (weightZero .bigraded) R.secondGraded

abbrev totalDiagram := postObj (total .filtered) R.first

def firstLead :
    DerivedHom (postObj (zeroPiece .filtered) R.first)
      (postObj (weightZero .graded) (postObj firstGr R.first)) :=
  ho (leadMap IndexedFiltered.firstShift R.first)

def secondLead :
    DerivedHom (postObj (zeroPiece .gradedFiltered) R.second) R.weightZeroDiagram :=
  ho (leadMap IndexedFiltered.secondShift R.second)

instance : IsIso R.firstLead :=
  (weakEq_leadMap IndexedFiltered.firstShift (by decide) R.first).isIso

instance : IsIso R.secondLead :=
  (weakEq_leadMap IndexedFiltered.secondShift (by decide) R.second).isIso

def toFirstZeroPiece :
    DerivedHom R.weightZeroDiagram (postObj (zeroPiece .filtered) R.first) :=
  inv R.secondLead ≫ ho (collapseMap R.second) ≫
    inv ((homotopical_weightZero _).hoPostSplit R.firstComparison) ≫ inv R.firstLead

def compare : DerivedHom R.weightZeroDiagram R.totalDiagram :=
  R.toFirstZeroPiece ≫ ho (zeroInclusion R.first)

end ComparisonDiagram

variable {C Y : SplitDiagram J DG.DGCat} {T : SplitDiagram J (FilteredCat .bigraded)}

/-- Ribbon identifying a specific `DerivedHom` comparison. -/
structure ComparisonFactorization (w : DerivedHom C Y)
    (rise : DerivedHom C (postObj (weightZero _) T)) extends ComparisonDiagram J where
  totalMap : DerivedHom toComparisonDiagram.totalDiagram Y
  gradedMap : DerivedHom T toComparisonDiagram.secondGraded
  [iso_totalMap : IsIso totalMap]
  [iso_gradedMap : IsIso gradedMap]
  factors : rise ≫ (homotopical_weightZero _).hoPostSplit gradedMap ≫ toComparisonDiagram.compare ≫ totalMap = w

attribute [instance] ComparisonFactorization.iso_totalMap ComparisonFactorization.iso_gradedMap

end

end OAI.CategoryTheory.FilteredDG.FilteredCat
