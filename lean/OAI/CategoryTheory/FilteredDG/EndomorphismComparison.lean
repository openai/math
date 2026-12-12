import OAI.CategoryTheory.FilteredDG.MarkedComparisonDiagram
import OAI.Geometry.ExoticSphere.Holonomy.FilteredRestriction

/-!
Passing to the distinguished objects identifies the filtered comparison with the induced comparison
of endomorphism algebras.
-/

namespace OAI.CategoryTheory.FilteredDG.FilteredCat

noncomputable section

open DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK
open DG.SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J] [HasInitialNullary J]

section Tile

variable {X Y Z : SplitDiagram J DG.DGCat} {a : Pointing X} {b : Pointing Y} {c : Pointing Z}
  {U V W : SplitDiagram J (IndexedDG Unit)}
  {u : U ⟶ a.pointedDG} {v : V ⟶ b.pointedDG} {w : W ⟶ c.pointedDG}
  {f : DerivedHom X Y} {g : DerivedHom U V} {f' : DerivedHom Y Z} {g' : DerivedHom V W}

/-- Lift alignment square. -/
def MarkedSquare
    (f : DerivedHom X Y) (g : DerivedHom U V) (u : U ⟶ a.pointedDG) (v : V ⟶ b.pointedDG) : Prop :=
  g ≫ ho v = ho u ≫ a.pointedDGLift b f

lemma MarkedSquare.comp (p : MarkedSquare f g u v) (q : MarkedSquare f' g' v w) :
    MarkedSquare (f ≫ f') (g ≫ g') u w := by
  unfold MarkedSquare at *
  rw [assoc, q, ← assoc, p, assoc, a.pointedDGLift_comp b]

lemma MarkedSquare.invert (p : MarkedSquare f g u v) [IsIso f] [IsIso g] :
    MarkedSquare (inv f) (inv g) v u := by
  unfold MarkedSquare at *
  rw [← cancel_epi g, IsIso.hom_inv_id_assoc, ← assoc, p, assoc,
    ← a.pointedDGLift_comp b, IsIso.hom_inv_id, Pointing.pointedDGLift_id, comp_id]

lemma markedSquare_ho (f : X ⟶ Y) (g : U ⟶ V)
    (h : ∀ x, (g.app x).underlying ≫ (v.app x).underlying = (u.app x).underlying ≫ f.app x) :
    MarkedSquare (ho f) (ho g) u v := by
  rw [MarkedSquare, a.pointedDGLift_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (SplitDiagram.Hom.ext (funext fun x => IndexedDG.ext (h x)))

end Tile

local instance isoHo {C : Type*} [Category* C] [Relative C]
    {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso (ho f) := (WeakEq.iso f).isIso

section Curb
variable {c : GradingBounds} {X Y : SplitDiagram J (FilteredCat c)}
  {U V : SplitDiagram J (PointedCat c)}
  {a : Pointing X} {b : Pointing Y}

def restrictWeightZero (u : U ⟶ a.pointedFiltered) :
    postObj IndexedFiltered.weightZero U ⟶ (a.post (weightZero c)).pointedDG :=
  (SplitDiagram.post J IndexedFiltered.weightZero).map u ≫ a.pointedFiltered_base.hom

omit [HasInitialNullary J] in
lemma ho_restrictWeightZero (u : U ⟶ a.pointedFiltered) :
    ho (restrictWeightZero u) =
      IndexedFiltered.homotopical_weightZero.hoPostSplit (ho u) ≫
        ho a.pointedFiltered_base.hom := by
  rw [restrictWeightZero, ho_comp, Homotopical.hoPostSplit_ho]

lemma markedSquare_weightZero {f : DerivedHom X Y} {g : DerivedHom U V}
    {u : U ⟶ a.pointedFiltered} {v : V ⟶ b.pointedFiltered}
    (h : g ≫ ho v = ho u ≫ a.pointedFilteredLift b f) :
    MarkedSquare
      ((homotopical_weightZero c).hoPostSplit f) (IndexedFiltered.homotopical_weightZero.hoPostSplit
          g) (restrictWeightZero u) (restrictWeightZero v) := by
  rw [MarkedSquare, ho_restrictWeightZero, ho_restrictWeightZero, ← assoc, ← HoAction.comp, h,
      HoAction.comp, assoc, assoc]
  exact congrArg (_ ≫ ·) (a.pointedFilteredLift_base b f)

end Curb

variable {c : GradingBounds}

namespace ComparisonDiagram
variable (R : FilteredCat.ComparisonDiagram J)

abbrev firstGrPointing : Pointing (postObj firstGr R.first) := R.first.pointing.post _

abbrev collapsePointing : Pointing (postObj (FilteredCat.collapse _) R.second) :=
  R.second.pointing.post _

abbrev secondGrPointing : Pointing R.secondGraded := R.second.pointing.post _

abbrev collapsePointingIso :
    postObj IndexedFiltered.collapse R.second.pointing.pointedFiltered ≅
      R.collapsePointing.pointedFiltered :=
  R.second.pointing.pointedFiltered_cut (by exact Set.Subset.rfl)

abbrev weightZeroPointing : Pointing R.weightZeroDiagram := R.secondGrPointing.post _

abbrev totalPointing : Pointing R.totalDiagram := R.first.pointing.post _

def markedComparison : DerivedHom (postObj IndexedFiltered.firstGr R.first.pointing.pointedFiltered) (postObj IndexedFiltered.collapse R.second.pointing.pointedFiltered) :=
  ho (R.first.pointing.pointedFiltered_grading IndexedFiltered.firstShift).hom ≫
  R.firstGrPointing.pointedFilteredLift R.collapsePointing R.firstComparison ≫
  inv (ho R.collapsePointingIso.hom)

instance : IsIso R.markedComparison := by unfold markedComparison; infer_instance

def secondGrIso :
    postObj IndexedFiltered.secondGr R.second.pointing.pointedFiltered ≅
      R.secondGrPointing.pointedFiltered :=
  R.second.pointing.pointedFiltered_grading IndexedFiltered.secondShift

def VerticallyAcyclic : Prop :=
  ∀ x, IndexedFiltered.VerticallyAcyclic (R.secondGrPointing.pointedFiltered.obj x)

variable (h : R.VerticallyAcyclic)

def toMarked : FilteredDG.ComparisonDiagram J Unit where
  first := R.first.pointing.pointedFiltered
  second := R.second.pointing.pointedFiltered
  firstComparison := asIso R.markedComparison
  grVerticallyAcyclic x := (IndexedFiltered.verticallyAcyclic_iff (asIso (derivedEval x (ho R.secondGrIso.hom)))).mpr (h x)

lemma markedSquare_firstComparison :
    MarkedSquare ((homotopical_weightZero _).hoPostSplit R.firstComparison)
      (IndexedFiltered.homotopical_weightZero.hoPostSplit (R.toMarked h).firstComparison.hom)
      (restrictWeightZero (R.first.pointing.pointedFiltered_grading IndexedFiltered.firstShift).hom)
      (restrictWeightZero R.collapsePointingIso.hom) := by
  apply markedSquare_weightZero
  change R.markedComparison ≫ _ = _
  rw [markedComparison, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma markedSquare_firstLead :
    MarkedSquare
      R.firstLead (R.toMarked h).firstLead.hom R.first.pointing.pointedFiltered_zeroPiece.hom
      (restrictWeightZero (R.first.pointing.pointedFiltered_grading IndexedFiltered.firstShift).hom) := by
  apply markedSquare_ho
  intro x
  rfl

lemma markedSquare_secondLead :
    MarkedSquare
      R.secondLead (R.toMarked h).secondLead.hom R.second.pointing.pointedFiltered_zeroPiece.hom
      (restrictWeightZero R.secondGrIso.hom) := by
  apply markedSquare_ho
  intro x
  rfl

lemma markedSquare_collapseMap :
    MarkedSquare
      (ho (collapseMap R.second)) (R.toMarked h).collapseIso.hom
        R.second.pointing.pointedFiltered_zeroPiece.hom
      (restrictWeightZero R.collapsePointingIso.hom) := by
  apply markedSquare_ho
  intro x
  rfl

lemma markedSquare_zeroInclusion :
    MarkedSquare
      (ho (zeroInclusion R.first)) (ho (R.toMarked h).zeroIncl) R.first.pointing.pointedFiltered_zeroPiece.hom R.first.pointing.pointedFiltered_total.hom := by
  apply markedSquare_ho
  intro x
  rfl

private lemma flip {X Y : SplitDiagram J DG.DGCat} {a : Pointing X} {b : Pointing Y}
    {U V : SplitDiagram J (IndexedDG Unit)} {u : U ⟶ a.pointedDG} {v : V ⟶ b.pointedDG}
    {f : DerivedHom X Y} [inst : IsIso f] {g : Ho.of U ≅ Ho.of V}
    (p : MarkedSquare f g.hom u v) : MarkedSquare (inv f) g.inv v u := by
  simpa only [IsIso.Iso.inv_hom] using p.invert

lemma markedSquare_bridge :
    MarkedSquare R.toFirstZeroPiece (R.toMarked h).zeroPieceIso.hom (restrictWeightZero R.secondGrIso.hom) R.first.pointing.pointedFiltered_zeroPiece.hom := by
  simp only [ComparisonDiagram.zeroPieceIso, FilteredCat.ComparisonDiagram.toFirstZeroPiece,
      Iso.trans_hom, Iso.symm_hom]
  have i : IsIso R.firstLead := inferInstance
  have j : IsIso R.secondLead := inferInstance
  have k : IsIso ((homotopical_weightZero _).hoPostSplit R.firstComparison) := inferInstance
  have p := flip (inst := i) (R.markedSquare_firstLead h)
  have q := flip (inst := j) (R.markedSquare_secondLead h)
  have r := flip (inst := k)
    (g := IndexedFiltered.homotopical_weightZero.hoPostSplit.functor.mapIso (R.toMarked h).firstComparison) (R.markedSquare_firstComparison h)
  have t := q.comp ((R.markedSquare_collapseMap h).comp (r.comp p))
  exact t

lemma markedSquare_compare :
    MarkedSquare R.compare (R.toMarked h).compare (restrictWeightZero R.secondGrIso.hom) R.first.pointing.pointedFiltered_total.hom :=
  ((R.markedSquare_bridge h).comp (R.markedSquare_zeroInclusion h) :)

end ComparisonDiagram

def markedEndMap {X : SplitDiagram J DG.DGCat} {a : Pointing X}
    {U : SplitDiagram J (IndexedDG Unit)} (u : DerivedHom U a.pointedDG) :
    DerivedHom (postObj IndexedDG.endAlgebra U) a.endAlgebra :=
  IndexedDG.homotopical_endAlgebra.hoPostSplit u ≫ a.endComparisonIso.inv

section
variable {X Y : SplitDiagram J DG.DGCat} {a : Pointing X} {b : Pointing Y}
    {U V : SplitDiagram J (IndexedDG Unit)}

instance (u : DerivedHom U a.pointedDG) [IsIso u] : IsIso (markedEndMap u) := by
  unfold markedEndMap
  infer_instance

lemma markedEndMap_through
    {f : DerivedHom X Y} {g : DerivedHom U V} {u : DerivedHom U a.pointedDG}
      {v : DerivedHom V b.pointedDG}
    (h : g ≫ v = u ≫ a.pointedDGLift b f) :
    IndexedDG.homotopical_endAlgebra.hoPostSplit g ≫ markedEndMap v = markedEndMap u ≫
      a.derivedEnd b f := by
  rw [markedEndMap, markedEndMap, ← assoc, ← HoAction.comp, h, HoAction.comp,
    assoc, assoc]
  refine congrArg (IndexedDG.homotopical_endAlgebra.hoPostSplit u ≫ ·) ?_
  symm
  rw [Iso.inv_comp_eq]
  rw [← assoc, ← a.endComparison_natural, assoc, Iso.hom_inv_id, comp_id]

omit [HasInitialNullary J] in
lemma markedEndMap_pre (g : DerivedHom U V) (v : DerivedHom V b.pointedDG) :
    markedEndMap (g ≫ v) = IndexedDG.homotopical_endAlgebra.hoPostSplit g ≫ markedEndMap v := by
  rw [markedEndMap, markedEndMap, HoAction.comp, assoc]

end

abbrev markedAlgebraDiagram (T : SplitDiagram J (PointedCat c)) : SplitDiagram J BigradedDG.Morita.DGAlgebra :=
  postObj IndexedDG.endAlgebra (postObj IndexedFiltered.weightZero T)

def markedAlgebraMap : HoAction (markedAlgebraDiagram (J := J) (c := c)) :=
  IndexedFiltered.homotopical_weightZero.hoPostSplit.trans
    IndexedDG.homotopical_endAlgebra.hoPostSplit

omit [HasInitialNullary J] in
lemma derivedEval_markedAlgebraMap {T S : SplitDiagram J (PointedCat c)} (f : DerivedHom T S)
    (x : J) :
    derivedEval x (markedAlgebraMap f) = PointedCat.homotopical_weightZero.map
      (derivedEval x f) := by
  rw [markedAlgebraMap, HoAction.trans_apply, IndexedDG.homotopical_endAlgebra.view_hoPostSplit,
      IndexedFiltered.homotopical_weightZero.view_hoPostSplit]
  exact PointedCat.endAlgebra_weightZero _

section
variable {X Y : SplitDiagram J (FilteredCat c)}

def markedEndComparison (a : Pointing X) :
    DerivedHom (markedAlgebraDiagram a.pointedFiltered) (a.post (weightZero c)).endAlgebra :=
  markedEndMap (ho a.pointedFiltered_base.hom)

instance (a : Pointing X) : IsIso (markedEndComparison a) := by
  unfold markedEndComparison; infer_instance

@[reassoc]
lemma markedEndComparison_natural (a : Pointing X) (b : Pointing Y) (f : DerivedHom X Y) :
    markedAlgebraMap (a.pointedFilteredLift b f) ≫ markedEndComparison b =
      markedEndComparison a ≫ (a.post (weightZero c)).derivedEnd (b.post (weightZero c))
        ((homotopical_weightZero _).hoPostSplit f) :=
  markedEndMap_through (a.pointedFilteredLift_base b f)

end

lemma MarkedSquare.balance {X : SplitDiagram J (FilteredCat c)} {Y : SplitDiagram J DG.DGCat}
    {U : SplitDiagram J (PointedCat c)} {V : SplitDiagram J (IndexedDG Unit)}
    {a : Pointing X} {b : Pointing Y}
    {f : DerivedHom (postObj (weightZero c) X) Y}
    {g : DerivedHom (postObj IndexedFiltered.weightZero U) V}
    {u : U ⟶ a.pointedFiltered} {v : V ⟶ b.pointedDG}
    (t : MarkedSquare f g (restrictWeightZero u) v) :
    IndexedDG.homotopical_endAlgebra.hoPostSplit g ≫ markedEndMap (ho v) =
      markedAlgebraMap (ho u) ≫ markedEndComparison a ≫ (a.post (weightZero c)).derivedEnd b f := by
  have p := markedEndMap_through t
  rw [ho_restrictWeightZero, markedEndMap_pre, assoc] at p
  rw [markedAlgebraMap, HoAction.trans_apply, markedEndComparison]
  exact p

namespace ComparisonDiagram
variable (R : FilteredCat.ComparisonDiagram J) (h : R.VerticallyAcyclic)

def totalEndMap : DerivedHom (R.toMarked h).totalAlgebra R.totalPointing.endAlgebra :=
  markedEndMap (ho R.first.pointing.pointedFiltered_total.hom)

instance : IsIso (R.totalEndMap h) := by unfold totalEndMap; infer_instance

def markedGrMap : DerivedHom (R.toMarked h).secondGraded R.secondGrPointing.pointedFiltered :=
  ho R.secondGrIso.hom

instance : IsIso (R.markedGrMap h) := (WeakEq.iso _).isIso

@[reassoc]
lemma comparison_commutes :
    (R.toMarked h).algebraComparison ≫ R.totalEndMap h =
      markedAlgebraMap (R.markedGrMap h) ≫ markedEndComparison R.secondGrPointing ≫
        R.weightZeroPointing.derivedEnd R.totalPointing R.compare := by
  exact (R.markedSquare_compare h).balance

end ComparisonDiagram

end

end OAI.CategoryTheory.FilteredDG.FilteredCat
