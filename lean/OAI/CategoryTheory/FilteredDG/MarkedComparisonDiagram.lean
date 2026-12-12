import OAI.CategoryTheory.DG.FilteredPointing

/-!
For diagrams with marked objects, the filtered comparison induces a map on endomorphism algebras and
agrees with the comparison at each object.
-/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DG.Pointing
open _root_.CategoryTheory FilteredDG

attribute [local instance] DGCat.relativeDK

variable {J : Type} [SmallCategory J] [HasProjections J] [HasInitialNullary J]
    {X Y : SplitDiagram J DG.DGCat}

open SplitDiagram

def endComparison :
    BigradedDG.Morita.DGAlgebra.endAlg ⟶ IndexedDG.markPoint ⋙ IndexedDG.endAlgebra := 𝟙 _

local instance : NatTrans.IsMonoidal endComparison :=
  inferInstanceAs (NatTrans.IsMonoidal (𝟙 BigradedDG.Morita.DGAlgebra.endAlg))

omit [HasInitialNullary J] in
def endComparisonIso (r : Pointing X) :
    Ho.of r.endAlgebra ≅ Ho.of (postObj IndexedDG.endAlgebra r.pointedDG) :=
  WeakEq.isoHo (f := postNatComp endComparison r.pointed) (fun _ => WeakEq.id _)

lemma endComparison_natural (r : Pointing X) (s : Pointing Y) (f : DerivedHom X Y) :
    r.derivedEnd s f ≫ s.endComparisonIso.hom =
      r.endComparisonIso.hom ≫ IndexedDG.homotopical_endAlgebra.hoPostSplit (r.pointedDGLift s f) :=
  postNatComp_derivedPost endComparison endAlg_preservesDK homotopical_pointedDG
    IndexedDG.homotopical_endAlgebra (r.lift s f)

end DG.Pointing

namespace FilteredDG
open _root_.CategoryTheory Category DG IndexedFiltered DG.SplitDiagram

structure ComparisonDiagram (J : Type) [SmallCategory J] [HasProjections J] (I : Type) where
  first : SplitDiagram J (IndexedFiltered .filtered I)
  second : SplitDiagram J (IndexedFiltered .gradedFiltered I)
  firstComparison : Ho.of (postObj firstGr first) ≅ Ho.of (postObj collapse second)
  grVerticallyAcyclic (x : J) : GrVerticallyAcyclic (second.obj x)

namespace ComparisonDiagram

variable {J : Type} [SmallCategory J] [HasProjections J] {I : Type}
variable (R S : ComparisonDiagram J I)

abbrev secondGraded := postObj secondGr R.second

def evaluate (x : J) : ComparisonData I where
  first := R.first.obj x
  second := R.second.obj x
  firstComparison := (derivedEval x).functor.mapIso R.firstComparison
  grVerticallyAcyclic := R.grVerticallyAcyclic x

local instance instRate1 :
    NatTrans.IsMonoidal (show zeroPiece (I := I) ⟶ firstGr ⋙ weightZero from leadZero firstShift) :=
  leadZero_isMonoidal firstShift
local instance instRate2 :
    NatTrans.IsMonoidal (show zeroPiece (I := I) ⟶ secondGr ⋙ weightZero from leadZero secondShift) :=
  leadZero_isMonoidal secondShift
attribute [local instance] zeroToCollapse_isMonoidal zeroPiece_isMonoidal

def firstLead :
    Ho.of (postObj zeroPiece R.first) ≅ Ho.of (postObj weightZero (postObj firstGr R.first)) :=
  WeakEq.isoHo (f:=postNatComp (leadZero firstShift) R.first) (fun x =>
    @WeakEq.iso _ _ _ _ _ _ (iso_leadZero firstShift (by decide) (R.first.obj x)))

def secondLead :
    Ho.of (postObj zeroPiece R.second) ≅ Ho.of (postObj weightZero R.secondGraded) :=
  WeakEq.isoHo (f := postNatComp (leadZero secondShift) R.second) (fun x =>
    @WeakEq.iso _ _ _ _ _ _ (iso_leadZero secondShift (by decide) (R.second.obj x)))

def collapseIso :
    Ho.of (postObj zeroPiece R.second) ≅ Ho.of (postObj weightZero (postObj collapse R.second)) :=
  WeakEq.isoHo (f := postNatComp zeroToCollapse R.second)
    (fun x => (R.grVerticallyAcyclic x).weakEq_inclStageZero)

def zeroPieceIso :
    Ho.of (postObj weightZero R.secondGraded) ≅ Ho.of (postObj zeroPiece R.first) :=
  R.secondLead.symm ≪≫ R.collapseIso ≪≫ (homotopical_weightZero.hoPostSplit.functor.mapIso
      R.firstComparison).symm ≪≫ R.firstLead.symm

def zeroIncl : postObj zeroPiece R.first ⟶ postObj total R.first :=
  postNat (show zeroPiece ⟶ total from subcategoryIncl (HomSubcategory.zeroPiece _)) R.first

def compare : DerivedHom (postObj weightZero R.secondGraded) (postObj total R.first) :=
  R.zeroPieceIso.hom ≫ ho R.zeroIncl

section

variable (R : ComparisonDiagram J Unit)

abbrev totalAlgebra := postObj IndexedDG.endAlgebra (postObj total R.first)

abbrev gradedAlgebra := postObj IndexedDG.endAlgebra (postObj weightZero R.secondGraded)

def algebraIso :
    Ho.of R.gradedAlgebra ≅ Ho.of (postObj IndexedDG.endAlgebra (postObj zeroPiece R.first)) :=
  IndexedDG.homotopical_endAlgebra.hoPostSplit.functor.mapIso R.zeroPieceIso

def algebraComparison : DerivedHom R.gradedAlgebra R.totalAlgebra :=
  IndexedDG.homotopical_endAlgebra.hoPostSplit R.compare

end

lemma compatible_active {x y : J} {f : x ⟶ y} (h : Active f) :
    ComparisonData.Compatible (R.evaluate x) (R.evaluate y) (ho (R.first.map h)) (ho (R.second.map h)) := by
  rw [ComparisonData.Compatible, Homotopical.map_ho, Homotopical.map_ho]
  exact (derivedEval_natural h R.firstComparison.hom).symm

end ComparisonDiagram
end FilteredDG
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FilteredDG
open _root_.CategoryTheory Category DG IndexedFiltered DG.SplitDiagram

namespace ComparisonSquare

variable {C : Type*} [Category* C] {a b c d e : C}

/-- Characterize a bridge by the natural rectangle. -/
def Square (w : b ⟶ a) (x : b ⟶ c) (y : d ⟶ c) (z : e ⟶ d) (k : a ⟶ e) : Prop :=
  w ≫ k ≫ z ≫ y = x

lemma square (w : b ≅ a) (x : b ≅ c) (y : d ≅ c) (z : e ≅ d) :
    Square w.hom x.hom y.hom z.hom
      (w.symm ≪≫ x ≪≫ y.symm ≪≫ z.symm).hom := by simp [Square]

lemma Square.unique {w : b ⟶ a} {x : b ⟶ c} {y : d ⟶ c}
    {z : e ⟶ d} {k k' : a ⟶ e}
    [Epi w] [Mono z] [Mono y] (h : Square w x y z k) (h' : Square w x y z k') :
    k = k' :=
  (cancel_mono (z ≫ y)).mp ((cancel_epi w).mp ((show _ = _ from h).trans
    (show _ = _ from h').symm))

lemma Square.post {D : Type*} [Category* D] (F : C ⥤ D)
    {w : b ⟶ a} {x : b ⟶ c} {y : d ⟶ c} {z : e ⟶ d} {k : a ⟶ e}
    (h : Square w x y z k)
    (w' : F.obj b ⟶ F.obj a) (x' : F.obj b ⟶ F.obj c)
    (y' : F.obj d ⟶ F.obj c) (z' : F.obj e ⟶ F.obj d)
    (hw : F.map w = w') (hx : F.map x = x') (hy : F.map y = y') (hz : F.map z = z') :
    Square w' x' y' z' (F.map k) := by
  unfold Square at h ⊢
  rw [← hw, ← hx, ← hy, ← hz, ← F.map_comp, ← F.map_comp, ← F.map_comp, h]

lemma via {X Y : Type*} [Category* X] [Category* Y] [Relative X] [Relative Y]
    {F : X → Y} (T : HoAction F) {a b c d e : X}
    {w : DerivedHom b a} {x : DerivedHom b c} {y : DerivedHom d c} {z : DerivedHom e d}
      {k : DerivedHom a e}
    (h : Square w x y z k)
    {w' : DerivedHom (F b) (F a)} {x' : DerivedHom (F b) (F c)}
    {y' : DerivedHom (F d) (F c)} {z' : DerivedHom (F e) (F d)}
    (hw : T w = w') (hx : T x = x') (hy : T y = y') (hz : T z = z') :
    Square w' x' y' z' (T k) :=
  h.post T.functor _ _ _ _ hw hx hy hz

end ComparisonSquare

variable {J : Type} [SmallCategory J] [HasProjections J] {I : Type}

lemma ComparisonData.square (R : ComparisonData I) :
    ComparisonSquare.Square R.secondLead.hom (ho (zeroToCollapse.app R.second))
      ((homotopical_weightZero (c := .graded)).map R.firstComparison.hom) R.firstLead.hom
        R.zeroPieceIso.hom :=
  ComparisonSquare.square R.secondLead R.grVerticallyAcyclic.weakEq_inclStageZero.isoHo
    ((homotopical_weightZero (c := .graded)).lift.mapIso R.firstComparison) R.firstLead

lemma ComparisonData.square_unique (R : ComparisonData I) (k : DerivedHom (weightZero.obj R.secondGraded) (zeroPiece.obj R.first))
    (h : ComparisonSquare.Square R.secondLead.hom (ho (zeroToCollapse.app R.second))
      ((homotopical_weightZero (c := .graded)).map R.firstComparison.hom) R.firstLead.hom k) :
    k = R.zeroPieceIso.hom :=
  @ComparisonSquare.Square.unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstanceAs (Mono (((homotopical_weightZero (c := .graded)).lift.mapIso
            R.firstComparison).hom)))
    h R.square

namespace ComparisonDiagram
variable (R : ComparisonDiagram J I)

attribute [local instance] instRate1 instRate2 zeroToCollapse_isMonoidal

lemma square :
    ComparisonSquare.Square R.secondLead.hom R.collapseIso.hom
      (homotopical_weightZero.hoPostSplit R.firstComparison.hom)
      R.firstLead.hom R.zeroPieceIso.hom :=
  ComparisonSquare.square R.secondLead R.collapseIso
    (homotopical_weightZero.hoPostSplit.functor.mapIso R.firstComparison) R.firstLead

lemma derivedEval_firstLead (x : J) :
    derivedEval x R.firstLead.hom = (R.evaluate x).firstLead.hom :=
  derivedEval_ho x (postNatComp (leadZero firstShift) R.first)

lemma derivedEval_secondLead (x : J) :
    derivedEval x R.secondLead.hom = (R.evaluate x).secondLead.hom :=
  derivedEval_ho x (postNatComp (leadZero secondShift) R.second)

lemma derivedEval_collapseIso (x : J) :
    derivedEval x R.collapseIso.hom = ho (zeroToCollapse.app (R.second.obj x)) :=
  derivedEval_ho x (postNatComp zeroToCollapse R.second)

private lemma derivedEval_firstComparison (x : J) :
    derivedEval x (homotopical_weightZero.hoPostSplit R.firstComparison.hom) =
      (homotopical_weightZero (c := .graded)).map (R.evaluate x).firstComparison.hom :=
  homotopical_weightZero.view_hoPostSplit x R.firstComparison.hom

lemma derivedEval_zeroPieceIso (x : J) :
    derivedEval x R.zeroPieceIso.hom = (R.evaluate x).zeroPieceIso.hom :=
  (R.evaluate x).square_unique _ (ComparisonSquare.via (derivedEval x) R.square
    (R.derivedEval_secondLead x) (R.derivedEval_collapseIso x)
    (R.derivedEval_firstComparison x) (R.derivedEval_firstLead x))

lemma derivedEval_compare (x : J) :
    derivedEval x R.compare = (R.evaluate x).compare := by
  rw [compare, HoAction.comp, derivedEval_zeroPieceIso, derivedEval_ho]
  rfl

lemma derivedEval_algebraIso (R : ComparisonDiagram J Unit) (x : J) :
    derivedEval x R.algebraIso.hom = (R.evaluate x).algebraIso.hom :=
  (IndexedDG.homotopical_endAlgebra.view_hoPostSplit x R.zeroPieceIso.hom).trans
    (congrArg IndexedDG.homotopical_endAlgebra.map (R.derivedEval_zeroPieceIso x))

lemma derivedEval_algebraComparison (R : ComparisonDiagram J Unit) (x : J) :
    derivedEval x R.algebraComparison = (R.evaluate x).algebraComparison :=
  (IndexedDG.homotopical_endAlgebra.view_hoPostSplit x R.compare).trans
    (congrArg IndexedDG.homotopical_endAlgebra.map (R.derivedEval_compare x))

end ComparisonDiagram
end FilteredDG
end

end OAI.CategoryTheory
