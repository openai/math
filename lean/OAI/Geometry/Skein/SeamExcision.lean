import OAI.CategoryTheory.DG.BarColimitCriterion
import OAI.Geometry.Skein.Collar.EquivariantComparison
import OAI.Geometry.Skein.SeamAction.ExcisionLaws
import OAI.Geometry.Skein.SeamAction.GluingSquares

/-!
The two sides of a seam define an excision map and a Morita comparison for the cut action.
-/

/-! `ExcisionLaws` transfers along Morita equivalences. -/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Collar

lemma ExcisionLaws.morita {h : PhaseMode} {E G : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {f : E ⟶ G} (w : WeakEq f) :
    ExcisionLaws E ↔ ExcisionLaws G := by
  have cmp {Y} (R : CutFamily Y) (k : (R.splitDiagram h).Pair) :
      ((R.testPair E k).Rigid ↔ (R.testPair G k).Rigid) ∧
      (IsHocolim (ho ((R.testPair E k).joinCone trivial)) ↔
        IsHocolim (ho ((R.testPair G k).joinCone trivial))) := by
    let g : R.testPair E k ⟶ R.testPair G k :=
      ((k.preservesCuts.comp (R.cutAction h).rename.preservesSlots.toPreservesCuts).pull DGCat).map f
    have wg : WeakEq g := fun _ => w _
    exact ⟨SplitDiagram.rigid_iff_band g (fun _ _ => wg _), SplitDiagram.joinCone_morita _ wg⟩
  exact
    ⟨fun H => ⟨(SplitDiagram.segal_morita w).mp H.segal,
      fun R k => (cmp R k).1.mp (H.rigid R k),
      fun R k => (cmp R k).2.mp (H.excises R k)⟩,
     fun H => ⟨(SplitDiagram.segal_morita w).mpr H.segal,
      fun R k => (cmp R k).1.mpr (H.rigid R k),
      fun R k => (cmp R k).2.mpr (H.excises R k)⟩⟩

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

open _root_.CategoryTheory OAI.CategoryTheory.DG

namespace LeftRightSquare

theorem top_we {C : Type*} [SubstitutionSystem C] {E : SplitDiagram (TermContext C) DGCat}
    (h : E.Segal)
    {d e m : C} (a : C) (f : BarGluing.ActiveMap ctx⟦d, e⟧ ctx⟦m⟧) (w : WeakEq (E.act f)) :
    WeakEq (E.act (top a f)) := by
  have post : WeakEq (E.splitPartition (ContextPartition.first a ctx⟦m⟧)) := h _
  apply post.left.mp
  rw [top, BarGluing.splitMap_split, SplitDiagram.act_id]
  exact WeakEq.comp (h _) ((WeakEq.id _).tensor w)

end LeftRightSquare

variable {F : SpatialAlgebra.GlobalDiagram h}
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (s : ComparisonSpan F E)
    (cover : SpatialAlgebra.CoverGeneratedLocal F)

namespace CutAction
variable {d : SplitSeam.{0}} (R : CutAction h Y d) (k : d.Pair) (o : d.Closed)
         (c : ((R.splitData k o).seam h).Split)

abbrev onTwo (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :=
  k.preservesCuts.pullObj (R.rename.preservesSlots.pullObj E)

abbrev onOne (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :=
  (c.rename R.markingAssignment).preservesSlots.pullObj E

include s cover in
theorem we_joinSidesM (p q : d.Node) : WeakEq (E.act (R.joinSidesM k o c p q)) :=
  DGCat.DKEquivalence.morita (s.dk_placement ((R.splitData k o).joinSides c (R.eye p) (R.eye q))
      cover
    ((R.splitData k o).joinSides_used ..) ((R.splitData k o).joinSides_total ..))

include s cover in
theorem we_joinSidesZ : WeakEq (E.act (R.joinSidesZ k o c)) :=
  DGCat.DKEquivalence.morita (s.dk_placement ((R.splitData k o).pairingDataJoinSides h) cover
    (R.splitData k o).pairingDataJoinSides_used (R.splitData k o).pairingDataJoinSides_total)

def excisionMap (seg : E.Segal) : TraceComparison o (R.onTwo k E) (R.onOne k o c E) where
  vertexMap p := E.act (R.joinSidesM k o c p p)
  edgeMap p q := E.act (R.joinSidesAM k o c p q q p)
  joinMap := E.act (R.joinSidesZ k o c)
  leftSq p q := by
    have e := congrArg E.activeCat.map (R.joinSides_left k o c p q p)
    rw [E.activeCat.map_comp, E.activeCat.map_comp] at e
    exact e
  rightSq p q := by
    have e := congrArg E.activeCat.map (R.joinSides_right k o c q p q)
    rw [E.activeCat.map_comp, E.activeCat.map_comp] at e
    exact e
  closeSq p := by
    have e := congrArg E.activeCat.map (R.joinSides_close k o c p)
    rw [E.activeCat.map_comp, E.activeCat.map_comp] at e
    exact e
  vertex p := R.we_joinSidesM s cover k o c p p
  edge p q := LeftRightSquare.top_we seg (intervalColor (R.eye p) (R.eye q))
    ((R.splitData k o).joinSidesMove c (R.eye q) (R.eye p))
    (R.we_joinSidesM s cover k o c q p)
  endpoint := R.we_joinSidesZ s cover k o c

include s cover in
theorem excise [CofCategory DGCat] [BarGluing.HasBarGluing] (seg : E.Segal)
    (rigTwo : (R.onTwo k E).Rigid)
    (rigOne : (R.onOne k o c E).Rigid)
    (mono : IsHocolim (ho ((R.onOne k o c E).joinCone o))) :
    IsHocolim (ho ((R.onTwo k E).joinCone o)) :=
  (R.excisionMap s cover k o c seg).isDerivedColimit ((seg.pull _).pull _) rigTwo
    (seg.pull _) rigOne mono

end CutAction

theorem CutFamily.excise_cutFamily [CofCategory DGCat] [BarGluing.HasBarGluing]
    (R : CutFamily Y) (k : (R.splitDiagram h).Pair) (S : ComparisonSpan F E)
      (w : SpatialAlgebra.CoverGeneratedLocal F)
    (mono : SatisfiesExcision E)
    (rig : (k.preservesCuts.pullObj ((R.cutAction h).rename.preservesSlots.pullObj E)).Rigid) :
    IsHocolim (ho ((k.preservesCuts.pullObj ((R.cutAction h).rename.preservesSlots.pullObj
            E)).joinCone trivial)) := by
  let c := (((R.cutAction h).splitData k trivial).seam h).canonical
  exact (R.cutAction h).excise S w k trivial c mono.segal rig (mono.rigid c) (mono.excises c)

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Collar SeamAction

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

namespace SeamAction.CutAction
variable {d : SplitSeam.{0}}
variable (R : CutAction h Y d)
variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

private lemma pull_eq {J : Type} [SmallCategory J] [HasProjections J]
    {u v : J ⥤ TermContext (BoundaryColor h)} (e : u = v)
    (r : PreservesCuts u) (s : PreservesCuts v) : r.pullObj E = s.pullObj E := by
  subst v; rfl

lemma loom (k : d.Pair) :
    (R.onTwo k E).seamAction =
      (R.markingAssignment.intervalColorRename.preservesSlots.pullObj E).actionOfGenerators := by
  unfold onTwo
  rw [← SplitDiagram.actionOfGenerators_splitSeam]
  exact congrArg SplitDiagram.actionOfGenerators (pull_eq E R.cylinder_square
    (d.arrowWordMap.rename.preservesSlots.toPreservesCuts.comp R.rename.preservesSlots.toPreservesCuts)
    R.markingAssignment.intervalColorRename.preservesSlots.toPreservesCuts)

end SeamAction.CutAction

namespace SeamGrammar.SatisfiesExcision
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (m : SatisfiesExcision E)
include m

lemma rigid_testPair (R : CutFamily Y) (k : (R.splitDiagram h).Pair) :
    (R.testPair E k).Rigid := by
  change BarGluing.MarkedComposition.Rigid ((R.cutAction h).onTwo k E).seamAction
  rw [CutAction.loom]
  exact m.rigidIntervals Y

lemma pairExcision [CofCategory DGCat] [BarGluing.HasBarGluing]
    {F : SpatialAlgebra.GlobalDiagram h} (S : ComparisonSpan F E)
      (w : SpatialAlgebra.CoverGeneratedLocal F) :
    ExcisionLaws E :=
  ⟨m.segal, m.rigid_testPair,
    fun R k => R.excise_cutFamily k S w m (m.rigid_testPair R k)⟩

end SeamGrammar.SatisfiesExcision

namespace Collar.EquivariantModel
variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R)

lemma seamExcision [CofCategory DGCat] [BarGluing.HasBarGluing]
    (w : S.Covered) (m : SeamGrammar.SatisfiesExcision (M.classDiagram h)) :
    ExcisionLaws (M.classDiagram h) :=
  m.pairExcision (M.comparisonSpan h) (w h)

lemma seamExcision_completion
    (H : ExcisionLaws (M.classDiagram h)) : ExcisionLaws (M.completedDiagram h) :=
  (ExcisionLaws.morita (f := M.completion h) (M.morita_completion h)).mp H

end Collar.EquivariantModel

end

end OAI.Geometry.Skein
