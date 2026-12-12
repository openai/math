import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.CategoryTheory.FilteredDG.IndexedMonoidalFunctors

/-!
Pointings in filtered DG diagrams induce comparison maps compatible with the grading and with
restriction to the degree-zero piece.
-/

namespace OAI.CategoryTheory.DG.Pointing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory FilteredDG

variable {J : Type*} [Category* J] [HasProjections J]
variable {K : Type*} [Category* K] [HasProjections K]

section Patrol

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]
variable {D : Type*} [Category* D] [Relative D]

structure DerivedAction (P : {X : SplitDiagram J C} → Pointing X → D) where
  mapHom {X Y} (r : Pointing X) (s : Pointing Y) (f : X ⟶ Y) : P r ⟶ P s
  map {X Y} (r : Pointing X) (s : Pointing Y) (f : DerivedHom X Y) : DerivedHom (P r) (P s)
  id {X} (r : Pointing X) : map r r (𝟙 _) = 𝟙 _
  comp {X Y Z} (r : Pointing X) (s : Pointing Y) (t : Pointing Z) (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    map r t (f ≫ g) = map r s f ≫ map s t g
  map_ho {X Y} (r : Pointing X) (s : Pointing Y) (f : X ⟶ Y) :
    map r s (ho f) = ho (mapHom r s f)

namespace DerivedAction

variable {P Q : {X : SplitDiagram J C} → Pointing X → D} (p : DerivedAction P)
variable {X Y : SplitDiagram J C} (r : Pointing X) (s : Pointing Y)

def canonical [HasInitialNullary J] : HoAction (fun X : SplitDiagram J C => P X.pointing) where
  map f := p.map _ _ f
  id _ := p.id _
  comp _ _ := p.comp _ _ _ _ _

lemma natural [HasInitialNullary J] (q : DerivedAction Q)
    (a : ∀ {Z} (r : Pointing Z), P r ⟶ Q r)
    (h : ∀ {X Y} (r : Pointing X) (s : Pointing Y) (f : X ⟶ Y),
      p.mapHom r s f ≫ a s = a r ≫ q.mapHom r s f)
    (r : Pointing X) (s : Pointing Y) (f : DerivedHom X Y) :
    p.map r s f ≫ ho (a s) = ho (a r) ≫ q.map r s f := by
  rw [Subsingleton.elim r X.pointing, Subsingleton.elim s Y.pointing]
  refine p.canonical.natural q.canonical (fun Z => ho (a Z.pointing)) ?_ f
  intro X Y g
  simp only [canonical, map_ho, ← ho_comp, h]

lemma iso (f : DerivedHom X Y) [IsIso f] : IsIso (p.map r s f) :=
  ⟨p.map s r (inv f),
   by rw [← comp, IsIso.hom_inv_id,id],
   by rw [← comp, IsIso.inv_hom_id,id]⟩

variable {E : Type*} [Category* E] [Relative E]

def postcompose {G : D ⥤ E} (d : Homotopical G) :
    DerivedAction (fun r => G.obj (P r)) where
  mapHom r s f := G.map (p.mapHom r s f)
  map r s f := d.map (p.map r s f)
  id _ := by rw [p.id,Homotopical.map_id]
  comp r s t f g := by rw [p.comp r s,Homotopical.map_comp]
  map_ho _ _ _ := by rw [p.map_ho,Homotopical.map_ho]

variable [MonoidalCategory E] [SymmetricCategory E]

def precompose {G : SplitDiagram K E ⥤ SplitDiagram J C} (d : Homotopical G)
    (v : ∀ {X}, Pointing X → Pointing (G.obj X)) :
    DerivedAction (fun r => P (v r)) where
  mapHom r s f := p.mapHom _ _ (G.map f)
  map r s f := p.map _ _ (d.map f)
  id _ := by rw [Homotopical.map_id,p.id]
  comp r s t f g := by rw [Homotopical.map_comp,p.comp _ (v s)]
  map_ho _ _ _ := by rw [Homotopical.map_ho,p.map_ho]

abbrev post {F : E ⥤ C} [F.Braided] (d : Homotopical F) :
    DerivedAction (fun r => P (Pointing.post r F)) :=
  p.precompose (d.splitDiagramPost J) _

end DerivedAction

def pointedDerivedAction [HasInitialNullary J] :
    DerivedAction (fun {X : SplitDiagram J C} (r : Pointing X) => r.pointed) where
  mapHom := Pointing.map
  map := lift
  id := lift_id
  comp := lift_comp
  map_ho := lift_ho

end Patrol

section

variable {c : GradingBounds} {X Y Z : SplitDiagram J (FilteredCat c)}
variable (r : Pointing X) (s : Pointing Y) (t : Pointing Z)

def pointedFiltered : SplitDiagram J (PointedCat c) :=
  SplitDiagram.postObj IndexedFiltered.markPoint r.pointed

lemma segal_pointedFiltered (h : X.Segal) : r.pointedFiltered.Segal :=
  (h.pointed r).post IndexedFiltered.homotopical_markPoint

variable [HasInitialNullary J]

def pointedFilteredDerivedAction :
    DerivedAction (fun {X : SplitDiagram J (FilteredCat c)}
        (r : Pointing X) => r.pointedFiltered) :=
  pointedDerivedAction.postcompose (IndexedFiltered.homotopical_markPoint.splitDiagramPost J)

def pointedFilteredLift (f : DerivedHom X Y) : DerivedHom r.pointedFiltered s.pointedFiltered :=
  pointedFilteredDerivedAction.map r s f

instance (f : DerivedHom X Y) [IsIso f] : IsIso (r.pointedFilteredLift s f) :=
  pointedFilteredDerivedAction.iso r s f

end

attribute [local instance] DGCat.relativeDK

lemma homotopical_pointedDG : Homotopical IndexedDG.markPoint :=
  fun _ _ _ h => IndexedDG.markPoint_weakEq _ h.1

variable {X Y Z : SplitDiagram J DG.DGCat}
variable (r : Pointing X) (s : Pointing Y) (t : Pointing Z)

def pointedDG : SplitDiagram J (IndexedDG Unit) :=
  SplitDiagram.postObj IndexedDG.markPoint r.pointed

variable [HasInitialNullary J]

def pointedDGDerivedAction :
    DerivedAction (fun {X : SplitDiagram J DG.DGCat} (r : Pointing X) => r.pointedDG) :=
  pointedDerivedAction.postcompose (homotopical_pointedDG.splitDiagramPost J)

def pointedDGMap (f : X ⟶ Y) : r.pointedDG ⟶ s.pointedDG := pointedDGDerivedAction.mapHom r s f

def pointedDGLift (f : DerivedHom X Y) : DerivedHom r.pointedDG s.pointedDG :=
  pointedDGDerivedAction.map r s f

lemma pointedDGLift_id : r.pointedDGLift r (𝟙 _) = 𝟙 _ := pointedDGDerivedAction.id r

lemma pointedDGLift_ho (f : X ⟶ Y) : r.pointedDGLift s (ho f) = ho (r.pointedDGMap s f) :=
  pointedDGDerivedAction.map_ho _ _ _

lemma pointedDGLift_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    r.pointedDGLift t (f ≫ g) = r.pointedDGLift s f ≫ s.pointedDGLift t g :=
  pointedDGDerivedAction.comp r s t f g

instance (f : DerivedHom X Y) [IsIso f] : IsIso (r.pointedDGLift s f) :=
  pointedDGDerivedAction.iso r s f

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory FilteredDG SplitDiagram

attribute [local instance] DGCat.relativeDK

variable {J : Type*} [Category* J] [HasProjections J]
variable {c d : GradingBounds} {u : Weight} {X Y : SplitDiagram J (FilteredCat c)}
variable (r : Pointing X) (s : Pointing Y)

section

variable {F : FilteredCat c ⥤ FilteredCat d} [F.Braided]
    {A : IndexedFiltered.ObjectAction F} (p : A.MonoidalObjects)

include p in

private lemma post_filteredPoint (x : J) :
    A.onObj ((r.pointedFiltered.obj x).markedObj ()) = (((r.post F).pointedFiltered.obj x).markedObj
        ()) :=
  (A.natural (r.point x) ()).symm.trans
    (congrArg (F.map (r.point x)).underlying.obj p.point.symm)

def pointedFilteredChange :
    letI := A.strong (I := Unit) p
    postObj A.liftFun r.pointedFiltered ≅ (r.post F).pointedFiltered := by
  letI := A.strong (I := Unit) p
  exact {
    hom := {
      app := fun x => ⟨𝟙 _, fun _ => post_filteredPoint r p x⟩
      natural := fun _ => IndexedFiltered.ext rfl
      unit := fun _ => IndexedFiltered.ext rfl
      split := fun c => IndexedFiltered.ext (SplitDiagram.Hom.split (𝟙 (postObj F X)) c) }
    inv := {
      app := fun x => ⟨𝟙 _, fun _ => (post_filteredPoint r p x).symm⟩
      natural := fun _ => IndexedFiltered.ext rfl
      unit := fun _ => IndexedFiltered.ext rfl
      split := fun c => IndexedFiltered.ext (SplitDiagram.Hom.split (𝟙 (postObj F X)) c) }
    hom_inv_id := SplitDiagram.Hom.ext (funext fun _ => IndexedFiltered.ext rfl)
    inv_hom_id := SplitDiagram.Hom.ext (funext fun _ => IndexedFiltered.ext rfl) }

end

section

variable {F : FilteredCat c ⥤ DG.DGCat} [F.Braided]
    {A : IndexedDG.ObjectAction F} (p : A.MonoidalObjects)

include p in

private lemma post_dgPoint (x : J) :
    A.onObj ((r.pointedFiltered.obj x).markedObj ()) = (((r.post F).pointedDG.obj x).markedObj
        ()) :=
  (A.natural (r.point x) ()).symm.trans
    (congrArg (F.map (r.point x)).obj p.point.symm)

def pointedDGChange :
    letI := A.strong (I := Unit) p
    postObj A.liftFun r.pointedFiltered ≅ (r.post F).pointedDG := by
  letI := A.strong (I := Unit) p
  exact {
    hom := {
      app := fun x => ⟨𝟙 _, fun _ => post_dgPoint r p x⟩
      natural := fun _ => IndexedDG.ext rfl
      unit := fun _ => IndexedDG.ext rfl
      split := fun c => IndexedDG.ext (SplitDiagram.Hom.split (𝟙 (postObj F X)) c) }
    inv := {
      app := fun x => ⟨𝟙 _, fun _ => (post_dgPoint r p x).symm⟩
      natural := fun _ => IndexedDG.ext rfl
      unit := fun _ => IndexedDG.ext rfl
      split := fun c => IndexedDG.ext (SplitDiagram.Hom.split (𝟙 (postObj F X)) c) }
    hom_inv_id := SplitDiagram.Hom.ext (funext fun _ => IndexedDG.ext rfl)
    inv_hom_id := SplitDiagram.Hom.ext (funext fun _ => IndexedDG.ext rfl) }

lemma pointedDGChange_natural [HasInitialNullary J] (w : Homotopical F)
    (h : Homotopical (A.liftFun (I := Unit))) (f : DerivedHom X Y) :
    letI := A.strong (I := Unit) p
    (h.splitDiagramPost J).map (r.pointedFilteredLift s f) ≫ ho (s.pointedDGChange p).hom =
      ho (r.pointedDGChange p).hom ≫
        (r.post F).pointedDGLift (s.post F) ((w.splitDiagramPost J).map f) := by
  let := A.strong (I := Unit) p
  exact (pointedFilteredDerivedAction.postcompose (h.splitDiagramPost J)).natural
    (pointedDGDerivedAction.post w)
    (fun r => (r.pointedDGChange p).hom)
    (fun _ _ g => SplitDiagram.Hom.ext (funext fun x => IndexedDG.ext
      ((Category.comp_id (F.map (g.app x))).trans (Category.id_comp _).symm))) r s f

end

def pointedFiltered_total [c.AddClosed] :
    postObj IndexedFiltered.total r.pointedFiltered ≅ (r.post (FilteredCat.total c)).pointedDG :=
  r.pointedDGChange (IndexedFiltered.totalPairs c)

def pointedFiltered_base :
    postObj IndexedFiltered.weightZero r.pointedFiltered ≅
      (r.post (FilteredCat.weightZero c)).pointedDG :=
  r.pointedDGChange (IndexedFiltered.weightZeroPairs c)

lemma pointedFilteredLift_base [HasInitialNullary J] (f : DerivedHom X Y) :
    (IndexedFiltered.homotopical_weightZero.splitDiagramPost J).map (r.pointedFilteredLift s f) ≫
      ho (s.pointedFiltered_base).hom =
      ho (r.pointedFiltered_base).hom ≫
        (r.post (FilteredCat.weightZero c)).pointedDGLift (s.post (FilteredCat.weightZero c))
          (((FilteredCat.homotopical_weightZero c).splitDiagramPost J).map f) :=
  r.pointedDGChange_natural s (IndexedFiltered.weightZeroPairs c)
    (FilteredCat.homotopical_weightZero c) IndexedFiltered.homotopical_weightZero f

def pointedFiltered_zeroPiece :
    postObj IndexedFiltered.zeroPiece r.pointedFiltered ≅
      (r.post (FilteredCat.zeroPiece c)).pointedDG :=
  r.pointedDGChange (IndexedFiltered.zeroPiecePairs c)

def pointedFiltered_cut [c.TensorCompatible d] (h : c.weights ⊆ d.weights) :
    postObj (IndexedFiltered.cut c d h) r.pointedFiltered ≅
      (r.post (FilteredCat.cut c d h)).pointedFiltered :=
  r.pointedFilteredChange (IndexedFiltered.cutPairs c d h)

def pointedFiltered_grading [GradingBounds.UnboundedOrZero c.cutoff] [c.TensorCompatible d]
    (h : FilteredCat.ShiftAllowed c d u) :
    postObj (IndexedFiltered.grading c d u h) r.pointedFiltered ≅
      (r.post (FilteredCat.grading c d u h)).pointedFiltered :=
  r.pointedFilteredChange (IndexedFiltered.gradingPairs c d u h)

end

end OAI.CategoryTheory.DG.Pointing
