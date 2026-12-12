import OAI.CategoryTheory.DG.SeamComparison
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.MarkingDiagrams

/-!
The module actions on the two sides of a cut vary naturally with embeddings of pieces.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2} {V W U : Type}
  {p : V → SurfacePoints h Y} {q : W → SurfacePoints h Y'} {r : U → SurfacePoints h Y''}
  {k : Manifold.Collars.OrientedEmbedding Y Y'} {l : Manifold.Collars.OrientedEmbedding Y' Y''}
  {j : V → W} {j' : W → U}

abbrev actionRestriction (p : V → SurfacePoints h Y) (b : Bool) :
    AlgebraDiagram.Indexing V (TermContext (BoundaryColor h)) :=
  (PathColor.mode V b).into (markingDiagram_tight p).toPreservesCuts

namespace PushesMarkings

variable (t : PushesMarkings k p q j) (s : PushesMarkings l q r j')

open OAI.CategoryTheory.DG.PathColor in
private theorem markingTransformation_square {x y} (f : x ⟶ y)
    {g} (e : (change j).map f = g) :
    (markingDiagram p).map f ≫ (markingTransformation t).app y =
      (markingTransformation t).app x ≫ (markingDiagram q).map g := by
  subst e; exact (markingTransformation t).naturality f

open OAI.CategoryTheory.DG.PathColor in
def sideTransformation (b : Bool) :
    AlgebraDiagram.Indexing.Map j (actionRestriction p b) (actionRestriction q b) where
  app x := (markingTransformation t).app ((mode V b).obj x)
  active x := markingTransformation_active t _
  nat f := by
    cases b
    · exact markingTransformation_square t _ (change_edgeContext_minus j f.hom)
    · exact markingTransformation_square t _ (change_edgeContext j f.hom)
  fst p := by
    cases b
    · exact (markingTransformation_square t _ (change_edgeContext_minus j p.fst)).symm
    · exact (markingTransformation_square t _ (change_edgeContext j p.fst)).symm

  snd p := by
    cases b
    · exact (markingTransformation_square t _ (change_edgeContext_minus j p.snd)).symm
    · exact (markingTransformation_square t _ (change_edgeContext j p.snd)).symm

theorem sideTransformation_refl (p : V → SurfacePoints h Y) (b x) :
    ((refl p).sideTransformation b).app x = 𝟙 _ :=
  markingTransformation_refl p ((PathColor.mode V b).obj x)

theorem sideTransformation_thenP (b x) :
    ((t.thenP s).sideTransformation b).app x =
      (t.sideTransformation b).app x ≫ (s.sideTransformation b).app (x.relabel j) :=
  markingTransformation_thenP t s ((PathColor.mode V b).obj x)

end PushesMarkings

namespace CutAction

variable {d : SplitSeam.{0}} (R : CutAction h Y d)

theorem change_preserves_side (b : Bool) :
    (d.algebraIndex b).into R.rename.preservesSlots.toPreservesCuts = actionRestriction R.eye b :=
  (PathColor.mode _ b).into_eq
    (s := d.pathColor_preservesSlots.toPreservesCuts.comp R.rename.preservesSlots.toPreservesCuts)
    (t := (markingDiagram_tight R.eye).toPreservesCuts) R.chord_square

def sideDiagram (b : Bool) (i : d.SideIndex b) :
    ModuleDiagram.Indexing (actionRestriction R.eye b) :=
  ((d.moduleIndex b i).into R.rename.preservesSlots.toPreservesCuts).retag
    (R.change_preserves_side b)

end CutAction

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2} {V W U : Type}
  {p : V → SurfacePoints h Y} {q : W → SurfacePoints h Y'} {r : U → SurfacePoints h Y''}
  {k : Manifold.Collars.OrientedEmbedding Y Y'} {l : Manifold.Collars.OrientedEmbedding Y' Y''}
  {j : V → W} {j' : W → U}

theorem map_eq_of_active_comp (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    {x y z : TermContext (BoundaryColor h)} {f : x ⟶ z} {g : x ⟶ y} {g' : y ⟶ z}
    (a : Active f) (b : Active g) (c : Active g') (e : f = g ≫ g') :
    E.map a = E.map b ≫ E.map c := by subst f; exact E.map_comp b c

theorem unison_map (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    {x : TermContext (BoundaryColor h)} {f : x ⟶ x} (a : Active f) (e : f = 𝟙 x) :
    E.map a = 𝟙 _ := by subst f; exact E.map_id x

abbrev actionDiagram (p : V → SurfacePoints h Y) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) :
    PathColor.Diagram V :=
  (markingDiagram_tight p).toPreservesCuts.pullObj E

theorem actionDiagram_ready {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (h : E.SegalCof) : (actionDiagram p E).SegalCof := h.pull _

def PushesMarkings.move (t : PushesMarkings k p q j)
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    PathColor.DiagramMap j (actionDiagram p E) (actionDiagram q E) :=
  .ofHom (((markingDiagram_tight p).toPreservesCuts.pullNat DGCat
    ((PathColor.change_trim j).preservesSlots.toPreservesCuts.comp
        (markingDiagram_tight q).toPreservesCuts)
    (markingTransformation t) (markingTransformation_active t)).app E)

theorem PushesMarkings.move_refl (p : V → SurfacePoints h Y)
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (x) :
    ((refl p).move E).app x = 𝟙 _ :=
  unison_map E (markingTransformation_active (.refl p) x) (markingTransformation_refl p x)

theorem PushesMarkings.move_thenP (t : PushesMarkings k p q j) (s : PushesMarkings l q r j')
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (x) :
    ((t.thenP s).move E).app x =
      (t.move E).app x ≫ (s.move E).app ((PathColor.change j).obj x) :=
  map_eq_of_active_comp E (markingTransformation_active (t.thenP s) x) (markingTransformation_active t x)
    (markingTransformation_active s ((PathColor.change j).obj x))
      (markingTransformation_thenP t s x)

namespace BoundaryPiece

variable (P : BoundaryPiece Y)

def singletonIndex (h : PhaseMode) : (b : Bool) → ((P.singletonFamily b).splitDiagram h).SideIndex b
  | true => ()
  | false => ()

abbrev pieceAction (h : PhaseMode) (b : Bool) :
    ModuleDiagram.Indexing (actionRestriction (Y := Y) (h := h) id b) :=
  ((P.singletonFamily b).cutAction h).sideDiagram b (P.singletonIndex h b)

abbrev moduleAction (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (b : Bool) :
    ModuleDiagram ((PathColor.mode (SurfacePoints h Y) b).realize (actionDiagram id E)) :=
  (P.pieceAction h b).realize E

theorem moduleAction_segal {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (w : E.Segal)
    (b : Bool) : (P.moduleAction E b).Segal :=
  (P.pieceAction h b).segal w

end BoundaryPiece

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

private theorem pulse_end {C : Type*} [SubstitutionSystem C] {n : ℕ} {a b : Fin n → C}
    (g : ∀ i, UnaryTerm (a i) (b i)) {x y z} (e : y = z)
    (u : x = TermContext.mk n a) (v : y = TermContext.mk n b) (w : z = TermContext.mk n b) :
    UnaryTerm.mapOfEq g u v ≫ eqToHom e = UnaryTerm.mapOfEq g u w := by
  cases e; exact comp_id _

namespace CutFamily

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {R : CutFamily Y}
  {T : CutFamily Y'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} {j : SurfacePoints h Y → SurfacePoints h Y'}

namespace Step

variable (s : Step k R T) (t : PushesMarkings k id id j)

theorem compatible : UnaryTerm.Natural
    (R.cutAction h).rename ((s.change t).wordMap.rename.comp (T.cutAction h).rename)
    (s.mapOfCutData t).pin :=
  (s.mapOfCutData t).rename_natural_of_aligned (R := R.cutAction h) (T := T.cutAction h) (s.aligned t)

def carry : (R.cutAction h).rename.functor ⟶
    (s.change t).wordMap.rename.functor ⋙ (T.cutAction h).rename.functor :=
  UnaryTerm.Natural.natTransComp (s.compatible t)

theorem carry_active (x) : Active ((s.carry t).app x) :=
  UnaryTerm.Natural.active_natTransComp (s.compatible t) x

theorem carry_head (x : OrderedContext (PathColor (SurfacePoints h Y))) :
    (s.carry t).app ((R.splitDiagram h).pathColor.obj x) ≫
      eqToHom (congrArg (T.cutAction h).rename.functor.obj ((s.change t).pathColor_obj x)) =
      (markingTransformation t).app x := by
  let e := congrArg (T.cutAction h).rename.functor.obj ((s.change t).pathColor_obj x)
  exact pulse_end (fun i => (t.boundaryMap (x.obj.color i)).classArrow) e
    (TermContext.pack_eq ..) (e.trans (TermContext.pack_eq ..)) (TermContext.pack_eq ..)

private theorem sideCompatibility (b : Bool) (x) :
    (((s.change t).preservesStrings b).algebraMap
      (R.cutAction h).rename.preservesSlots.toPreservesCuts
        (T.cutAction h).rename.preservesSlots.toPreservesCuts
      (s.carry t) (s.carry_active t)).app x =
      (t.sideTransformation b).app x := by
  change (s.carry t).app _ ≫
    (T.cutAction h).rename.functor.map (((s.change t).algebraComparison b).app x) = _
  rw [(((s.change t).algebraComparison_isEqToHom b x).map
        (T.cutAction h).rename.functor).choose_spec]
  exact s.carry_head t ((PathColor.mode _ b).obj x)

private abbrev inducedMap (b : Bool) (i : (R.splitDiagram h).SideIndex b) :=
  ((s.change t).preservesStrings b).moduleMap
    (R.cutAction h).rename.preservesSlots.toPreservesCuts
      (T.cutAction h).rename.preservesSlots.toPreservesCuts
    (s.carry t) (s.carry_active t) ((s.change t).moduleSlot_eq b i)

def sideTransformation (b : Bool) (i : (R.splitDiagram h).SideIndex b) :
    ModuleDiagram.Indexing.Map (t.sideTransformation b)
      ((R.cutAction h).sideDiagram b i)
      ((T.cutAction h).sideDiagram b ((s.change t).sideIndex b i)) where
  app := (s.inducedMap t b i).app
  active := (s.inducedMap t b i).active
  nat := (s.inducedMap t b i).nat
  snd := (s.inducedMap t b i).snd
  fst p := by
    rw [← s.sideCompatibility t b]
    exact (s.inducedMap t b i).fst p

theorem sideTransformation_eq (b : Bool) (i : (R.splitDiagram h).SideIndex b) (x) :
    (s.carry t).app (((R.splitDiagram h).moduleIndex b i).obj x) ≫
      eqToHom (congrArg (T.cutAction h).rename.functor.obj ((s.change t).part_obj b i x)) =
      (s.sideTransformation t b i).app x := by
  refine Eq.trans ?_
    (((s.change t).preservesStrings b).moduleMap_app
      (R.cutAction h).rename.preservesSlots.toPreservesCuts (T.cutAction h).rename.preservesSlots.toPreservesCuts
      (s.carry t) (s.carry_active t) ((s.change t).moduleSlot_eq b i) x).symm
  rw [(((s.change t).moduleComparison_isEqToHom b i x).map
        (T.cutAction h).rename.functor).choose_spec]

theorem sideTransformation_vertex_west (i : R.West) (p) :
    (s.sideTransformation t false i).app (one p) = ((s.west i).route false
        (t p)).classArrow.singletonMap :=
  rfl

theorem sideTransformation_vertex_east (i : R.East) (p) :
    (s.sideTransformation t true i).app (one p) = ((s.east i).route true
        (t p)).classArrow.singletonMap :=
  rfl

end Step
end CutFamily

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

namespace CutFamily

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}

section
variable (R : CutFamily Y) (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

abbrev restrictedDiagram : SplitDiagram (TermContext (R.splitDiagram h).Slot) DGCat :=
  (R.cutAction h).rename.preservesSlots.toPreservesCuts.pullObj E

theorem restrictedDiagram_ready {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (w : E.SegalCof) : (R.restrictedDiagram E).SegalCof :=
  w.pull _

theorem actionDiagram_eq : (R.restrictedDiagram E).pathRestriction = actionDiagram id E :=
  E.pull_same
    (s := (R.splitDiagram h).pathColor_preservesSlots.toPreservesCuts.comp
        (R.cutAction h).rename.preservesSlots.toPreservesCuts)
    (t := (markingDiagram_tight (Y := Y) (h := h) id).toPreservesCuts)
    (R.cutAction h).chord_square

def cylinderComparison : (R.restrictedDiagram E).pathRestriction ⟶ actionDiagram id E :=
  SplitDiagram.identify (R.actionDiagram_eq E)

end

variable {R : CutFamily Y} {T : CutFamily Y'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} {j : SurfacePoints h Y → SurfacePoints h Y'}

namespace Step

variable (s : Step k R T) (t : PushesMarkings k id id j)
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

def pass : SplitDiagram.SeamMap (s.change t) (R.restrictedDiagram E) (T.restrictedDiagram E) :=
  ((R.cutAction h).rename.preservesSlots.toPreservesCuts.pullNat DGCat
    ((s.change t).wordMap.rename.preservesSlots.toPreservesCuts.comp
        (T.cutAction h).rename.preservesSlots.toPreservesCuts)
    (s.carry t) (s.carry_active t)).app E

private theorem respectsSideAction {x : TermContext (R.splitDiagram h).Slot} {y}
    (e : (s.change t).wordMap.rename.functor.obj x = y)
    {f : (R.cutAction h).rename.functor.obj x ⟶ (T.cutAction h).rename.functor.obj y}
    (a : Active f)
    (w : (s.carry t).app x ≫
      eqToHom (congrArg (T.cutAction h).rename.functor.obj e) = f) :
    (s.pass t E).appAt e = E.map a := by
  subst y
  rw [eqToHom_refl, comp_id] at w
  subst f; rfl

theorem pass_headline (x) :
    (s.pass t E).pathRestriction.app x = (t.move E).app x :=
  s.respectsSideAction t E ((s.change t).pathColor_obj x) (markingTransformation_active t x)
    (s.carry_head t x)

theorem cylinderComparison_nat (x) :
    (R.cylinderComparison E).app x ≫ (t.move E).app x =
      (s.pass t E).pathRestriction.app x ≫ (T.cylinderComparison E).app
        ((PathColor.change j).obj x) := by
  rw [s.pass_headline]
  exact (id_comp ((t.move E).app x)).trans (comp_id _).symm

theorem pass_part (b i x) :
    ((s.pass t E).part b i).app x = E.map ((s.sideTransformation t b i).active x) :=
  s.respectsSideAction t E ((s.change t).part_obj b i x) ((s.sideTransformation t b i).active x)
    (s.sideTransformation_eq t b i x)

end Step
end CutFamily

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

namespace PieceEmbeddingAt

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2}
    {P : BoundaryPiece Y} {P' : BoundaryPiece Y'} {P'' : BoundaryPiece Y''}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} {l : Manifold.Collars.OrientedEmbedding Y' Y''}
    {j : SurfacePoints h Y → SurfacePoints h Y'} {j' : SurfacePoints h Y' → SurfacePoints h Y''}
    (u : PieceEmbedding k P P') (v : PieceEmbedding l P' P'')
    (t : PushesMarkings k id id j) (s : PushesMarkings l id id j')

def sideMap (b : Bool) : CutFamily.Step k (P.singletonFamily b) (P'.singletonFamily b) where
  w := id
  e := id
  ok := id
  west _ := u
  east _ := u
  cutEmbedding g := g.elim
  left g := g.elim
  right g := g.elim

def inducedActionMap : (b : Bool) →
    ModuleDiagram.Indexing.Map (t.sideTransformation b) (P.pieceAction h b) (P'.pieceAction h b)
  | true => (u.sideMap true).sideTransformation t true ()
  | false => (u.sideMap false).sideTransformation t false ()

def moduleAction (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (b : Bool) :
    ModuleDiagram.Map ((t.move E).oriented b) (P.moduleAction E b) (P'.moduleAction E b) :=
  (u.inducedActionMap t b).realize E

theorem route_thenP (b) {p : SurfacePoints h Y} {q r}
    (hp : PushesMarking k p q) (hq : PushesMarking l q r) :
    (u.thenP v).route b (hp.thenP hq) = (u.route b hp).seq (v.route b hq) :=
  UnaryEmbedding.ext rfl

theorem route_line_thenP (b) (p) :
    ((u.thenP v).route b (t.thenP s p)).classArrow.singletonMap =
      (u.route b (t p)).classArrow.singletonMap ≫
        (v.route b (s (j p))).classArrow.singletonMap := by
  rw [route_thenP u v b (t p) (s (j p)), UnaryEmbedding.pin_seq, UnaryTerm.singletonMap_comp]

theorem inducedActionMap_thenP (b : Bool) (x) :
    ((u.thenP v).inducedActionMap (t.thenP s) b).app x =
      (u.inducedActionMap t b).app x ≫ (v.inducedActionMap s b).app (x.relabel j) := by
  refine ((u.thenP v).inducedActionMap (t.thenP s) b).comparisonData.check
    ((u.inducedActionMap t b).comparisonData.comp (v.inducedActionMap s b).comparisonData)
    (t.sideTransformation_thenP s b) (fun p => ?_) x
  cases b
  · exact u.route_line_thenP v t s false p
  · exact u.route_line_thenP v t s true p

variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

theorem moduleAction_thenP (b x) :
    ((u.thenP v).moduleAction (t.thenP s) E b).app x =
      (u.moduleAction t E b).app x ≫ (v.moduleAction s E b).app (x.relabel j) :=
  map_eq_of_active_comp E (((u.thenP v).inducedActionMap (t.thenP s) b).active x)
    ((u.inducedActionMap t b).active x) ((v.inducedActionMap s b).active (x.relabel j))
      (u.inducedActionMap_thenP v t s b x)

end PieceEmbeddingAt

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

namespace CutFamily

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}

namespace Step

variable {R T : CutFamily Y} (s : Step (.refl Y) R T)

def TrivialOnMarks (h : PhaseMode) : Prop :=
  ∀ c, UnaryTerm.IsIdentity ((s.mapOfCutData (n := id) (h := h) PushesMarking.refl).pin c)

private theorem vacuum_carry (hush : s.TrivialOnMarks h) (x) :
    IsEqToHom ((s.carry (h := h) (.refl id)).app x) :=
  UnaryTerm.Natural.isEqToHom_natTrans (s.compatible (.refl id)) hush
    (R.cutAction h).rename.functor_eq_raw
    ((s.change (n := id) PushesMarking.refl).wordMap.rename.comp_eq_raw (T.cutAction h).rename) x

def sideActionMap (b : Bool) (i : (R.splitDiagram h).SideIndex b) :
    ModuleDiagram.Indexing.Hom ((R.cutAction h).sideDiagram b i)
      ((T.cutAction h).sideDiagram b ((s.change (n := id) PushesMarking.refl).sideIndex b i)) :=
  (s.sideTransformation (.refl id) b i).adapt (PushesMarkings.sideTransformation_refl id b)

theorem identityOnMarks_sideActionMap (hush : s.TrivialOnMarks h) (b : Bool)
    (i : (R.splitDiagram h).SideIndex b) (x) :
    IsEqToHom ((s.sideActionMap b i).app x) := by
  change IsEqToHom ((s.sideTransformation (.refl id) b i).app x)
  rw [← s.sideTransformation_eq]
  exact (s.vacuum_carry hush _).comp (.of_eq _)

end Step

variable (R : CutFamily Y)

def admitEast (i : R.East) :
    Step (.refl Y) ((R.east i).singletonFamily true) R where
  w := Empty.elim
  e _ := i
  ok a := a.elim
  west w := Empty.elim w
  east _ := .refl _
  cutEmbedding a := a.elim
  left a := a.elim
  right a := a.elim

def admitWest (i : R.West) :
    Step (.refl Y) ((R.west i).singletonFamily false) R where
  w _ := i
  e := Empty.elim
  ok a := a.elim
  west _ := .refl _
  east e := Empty.elim e
  cutEmbedding a := a.elim
  left a := a.elim
  right a := a.elim

private theorem pin_still {a : BoundaryColor h} (p : UnaryEmbedding a a)
    (g : p.ambient.f = id) : UnaryTerm.IsIdentity p.classArrow := by
  rw [UnaryEmbedding.ext (q := UnaryEmbedding.refl _) g]
  exact UnaryTerm.IsIdentity.of_refl UnaryEmbedding.pin_refl

private theorem admitEast_trivialOnMarks (i : R.East) : (R.admitEast i).TrivialOnMarks h := by
  intro c
  cases c with
  | arrow => exact pin_still _ rfl
  | west w => exact Empty.elim w
  | east => exact pin_still _ rfl
  | join _ _ a => exact a.elim

private theorem admitWest_trivialOnMarks (i : R.West) : (R.admitWest i).TrivialOnMarks h := by
  intro c
  cases c with
  | arrow => exact pin_still _ rfl
  | west => exact pin_still _ rfl
  | east e => exact Empty.elim e
  | join _ _ a => exact a.elim

def leaf : (b : Bool) → (R.splitDiagram h).SideIndex b → BoundaryPiece Y
  | true => R.east
  | false => R.west

private def insert : (b : Bool) → (i : (R.splitDiagram h).SideIndex b) →
    ModuleDiagram.Indexing.Hom ((R.leaf b i).pieceAction h b) ((R.cutAction h).sideDiagram b i)
  | true, i => (R.admitEast i).sideActionMap true ()
  | false, i => (R.admitWest i).sideActionMap false ()

variable (b : Bool) (i : (R.splitDiagram h).SideIndex b)

private theorem identityOnMarks_insert (x) : IsEqToHom ((R.insert b i).app x) := by
  cases b
  · exact (R.admitWest i).identityOnMarks_sideActionMap (R.admitWest_trivialOnMarks i) false () x
  · exact (R.admitEast i).identityOnMarks_sideActionMap (R.admitEast_trivialOnMarks i) true () x

def restriction :
    ModuleDiagram.Indexing.Hom ((R.cutAction h).sideDiagram b i) ((R.leaf b i).pieceAction h b) :=
  ((R.insert b i).rev (fun _ => .id _) (R.identityOnMarks_insert b i)).adapt (fun _ => rfl)

theorem identityOnMarks_restriction (x) : IsEqToHom ((R.restriction b i).app x) :=
  (R.identityOnMarks_insert b i x).isEqToHom_rev

end CutFamily

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

namespace CutFamily

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {R : CutFamily Y}
  {T : CutFamily Y'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} {j : SurfacePoints h Y → SurfacePoints h Y'}

namespace Step

variable (s : Step k R T) (t : PushesMarkings k id id j)

def pieceEmbedding : (b : Bool) → (i : (R.splitDiagram h).SideIndex b) →
    PieceEmbedding k (R.leaf b i) (T.leaf b ((s.change t).sideIndex b i))
  | true => s.east
  | false => s.west

theorem restriction_nat (b : Bool) (i : (R.splitDiagram h).SideIndex b) (x) :
    (R.restriction b i).app x ≫ ((s.pieceEmbedding t b i).inducedActionMap t b).app x =
      (s.sideTransformation t b i).app x ≫ (T.restriction b ((s.change t).sideIndex b i)).app
        (x.relabel j) := by
  refine ((R.restriction b i).comparisonData.comp ((s.pieceEmbedding t b i).inducedActionMap t
        b).comparisonData).check
    ((s.sideTransformation t b i).comparisonData.comp (T.restriction b ((s.change t).sideIndex b i)).comparisonData)
    (fun x => ?_) (fun p => ?_) x
  · exact (id_comp ((t.sideTransformation b).app x)).trans (comp_id _).symm
  · cases b
    · exact (id_comp (((s.west i).route false (t p)).classArrow.singletonMap)).trans
        (comp_id _).symm
    · exact (id_comp (((s.east i).route true (t p)).classArrow.singletonMap)).trans (comp_id _).symm

end Step

variable (R) (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

private theorem map_identityOnMarks {x y} {f : x ⟶ y}
    (a : Active f) (s : IsEqToHom f) :
    E.map a = eqToHom (congrArg E.obj s.choose) := by
  obtain ⟨rfl, rfl⟩ := s
  exact E.map_id _

def exitMap (b : Bool) (i : (R.splitDiagram h).SideIndex b) :
    ModuleDiagram.Map ((PathColor.mode _ b).morphism (R.cylinderComparison E))
      ((R.restrictedDiagram E).part b i)
      ((R.leaf b i).moduleAction E b) where
  app x := eqToHom (congrArg E.obj (R.identityOnMarks_restriction b i x).choose)
  maps := {
    nat {x y} f := by
      erw [← map_identityOnMarks E ((R.restriction b i).active y)
          (R.identityOnMarks_restriction b i y),
        ← map_identityOnMarks E ((R.restriction b i).active x) (R.identityOnMarks_restriction b i x)]
      exact ((R.restriction b i).induce E).maps.nat f
    split {x l r} p := by
      erw [← map_identityOnMarks E ((R.restriction b i).active x)
          (R.identityOnMarks_restriction b i x),
        ← map_identityOnMarks E ((R.restriction b i).active r) (R.identityOnMarks_restriction b i r)]
      exact ((R.restriction b i).induce E).maps.split p
  }

theorem exit_eq (b : Bool) (i : (R.splitDiagram h).SideIndex b) (x) :
    (R.exitMap E b i).app x = E.map ((R.restriction b i).active x) :=
  (map_identityOnMarks E _ (R.identityOnMarks_restriction b i x)).symm

theorem identityOnMarks_exit (b : Bool) (i : (R.splitDiagram h).SideIndex b) (x) :
    IsEqToHom ((R.exitMap E b i).app x) :=
  .of_eq (congrArg E.obj (R.identityOnMarks_restriction b i x).choose)

theorem exit_east_vertex (i : R.East) (p) :
    (R.exitMap E true i).app (one p) = 𝟙 _ := rfl

theorem exit_west_vertex (i : R.West) (p) :
    (R.exitMap E false i).app (one p) = 𝟙 _ := rfl

end CutFamily

theorem square_map {h : PhaseMode} (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    {x y z w} {f : x ⟶ y} {g : x ⟶ z} {f' : z ⟶ w} {g' : y ⟶ w}
    (a : Active f) (b : Active g) (c : Active f') (d : Active g')
    (e : f ≫ g' = g ≫ f') :
    E.map a ≫ E.map d = E.map b ≫ E.map c := by
  exact (E.map_comp a d).symm.trans (map_eq_of_active_comp E (a.comp d) b c e)

namespace CutFamily

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {R : CutFamily Y}
  {T : CutFamily Y'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} {j : SurfacePoints h Y → SurfacePoints h Y'}

namespace Step

variable (s : Step k R T) (t : PushesMarkings k id id j)

variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

theorem exit_nat (b : Bool) (i : (R.splitDiagram h).SideIndex b) (x) :
    (R.exitMap E b i).app x ≫ ((s.pieceEmbedding t b i).moduleAction t E b).app x =
      ((s.pass t E).part b i).app x ≫
        (T.exitMap E b ((s.change t).sideIndex b i)).app (x.relabel j) := by
  rw [R.exit_eq, T.exit_eq, s.pass_part]
  exact square_map E ((R.restriction b i).active x) ((s.sideTransformation t b i).active x)
    ((T.restriction b ((s.change t).sideIndex b i)).active (x.relabel j))
    (((s.pieceEmbedding t b i).inducedActionMap t b).active x)
    (s.restriction_nat t b i x)

end Step
end CutFamily

end

end OAI.Geometry.Skein.SeamAction
