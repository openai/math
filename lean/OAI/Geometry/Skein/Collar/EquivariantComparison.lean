import OAI.Geometry.Skein.Collar.EquivariantModel
import OAI.Geometry.Skein.Collar.HullComparison
import OAI.Geometry.Skein.Collar.ReflectionAndErasure

/-!
The canonical comparison with chamber hulls commutes with reflection and phase forgetting on the
span.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

def EquivariantModel.comparisonSpan {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) (h) :
    ComparisonSpan (S.globalDiagram h) (M.classDiagram h) where
  isLocal := S.isLocal h
  familyDiagram := M.familyDiagram h
  spatialMap := M.toSpatial h
  we_spatialMap := M.we_toSpatial h
  classMap := M.toClasses h
  we_classMap := M.we_toClasses h

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing
open OAI.CategoryTheory.DG.DGCat ComparisonSpan

variable {S : PhasePair} {R : S.Reflection} {h : PhaseMode}

abbrev ClosedExpression.reflected {a : BoundaryColor h} (x : ClosedExpression a) :
    ClosedExpression a.minus :=
  x.switched .minus

namespace ComparisonSpan

lemma passage_rev {F : GlobalDiagram h} (m : Mirror F) (s : PhasedSite h) :
    m.rev s ≫ opp.map (includeGeometricFiber _ _) =
      includeGeometricFiber _ s ≫ m.image.component _ := by
  rw [includeGeometricFiber, opp.map_comp, m.rev_enter_assoc, opp.map_comp]
  erw [m.flip_enter_assoc (PhasedTangle.site s), m.fiber_enter (vertex (PhasedTangle.site s))]
  rw [includeGeometricFiber, Category.assoc, Category.assoc]

lemma vignette_ray {J : Type*} [Category* J] [HasProjections J] {i : CutInvolution J}
    {P : SplitDiagram J DGCat} (m : (opInvolution.diagramInvolution i).Equivariant P)
    {a b : J} (e : IsEmpty (Slot a)) (t : a ⟶ b) :
    (m.component b).obj (P.nullaryObject e t) =
      P.nullaryObject (i.preservesCuts.blank _ e) (i.swap.map t) := by
  let := (HasObjectLabels.unique_obj P (i.preservesCuts.blank _ e)).some
  exact (obj_congr (m.component_map (Active.of_isEmpty e (f := t)))
    ((P.unit e).inv.obj ())).trans
    (congrArg (P.map (i.preservesCuts.active (Active.of_isEmpty e (f := t)))).obj
      (Subsingleton.elim ..))

end ComparisonSpan

namespace EquivariantModel
variable (M : EquivariantModel R) (a : BoundaryColor h)

def reflectPoint :
    (M.comparisonSpan h).pointDiagram.obj (geometricContext ctx⟦a⟧) ⟶
    opp.obj ((M.comparisonSpan h).pointDiagram.obj (geometricContext ctx⟦a.minus⟧)) :=
  (M.reflectFamily h).component ((atUnit h).obj _) ≫
    opp.map ((M.comparisonSpan h).pointDiagram.map (PhaseChange.minus.pinch_active a))

lemma reflectPoint_imprint (x : ClosedExpression a) :
    (M.reflectPoint a).obj ((M.comparisonSpan h).closedLabel x) =
      (M.comparisonSpan h).closedLabel x.reflected :=
  (congrArg
    ((M.comparisonSpan h).pointDiagram.map (PhaseChange.minus.pinch_active a)).obj
    (vignette_ray (M.reflectFamily h) ((constantFamily_unit_preservesCuts h).blank _ (ComparisonSpan.isEmpty_vacuum h))
      ((atUnit h).map (geometricArrow x)))).trans
    (PhaseChange.minus.imprint_switched (M.comparisonSpan h) x).symm

/-- Reflection in rod coordinates. -/
def reflectClosed :
    ((M.comparisonSpan h).closedFiber a).toCategory ⟶ opp.obj
      ((M.comparisonSpan h).closedFiber a.minus).toCategory :=
  liftToInduced (A := opp.obj ((M.comparisonSpan h).pointDiagram.obj _))
    (M.comparisonSpan h).closedLabel
    ((M.comparisonSpan h).includeClosedFiber a ≫ M.reflectPoint a) ClosedExpression.reflected
    (fun x => M.reflectPoint_imprint a x)

@[reassoc]
lemma reflectClosed_includeClosedFiber :
    M.reflectClosed a ≫ opp.map ((M.comparisonSpan h).includeClosedFiber a.minus) =
      (M.comparisonSpan h).includeClosedFiber a ≫ M.reflectPoint a :=
  liftToInduced_point ..

private lemma joinReflect {A B C D E F : DGCat}
    {f : A ⟶ opp.obj B} {g : B ⟶ C} {h : D ⟶ opp.obj E} {k k' : E ⟶ F}
    {i : A ⟶ D} {j : B ⟶ E} {l : C ⟶ F}
    (x : i ≫ h = f ≫ opp.map j) (y : g ≫ l = j ≫ k)
    (z : k = k') :
    (f ≫ opp.map g) ≫ opp.map l = i ≫ h ≫ opp.map k' := by
  rw [assoc, ← opp.map_comp, y, opp.map_comp, ←assoc, ←x, assoc, z]

lemma reflectPoint_release :
    M.reflectPoint a ≫ opp.map ((M.comparisonSpan h).classComparison.app _) =
      (M.comparisonSpan h).classComparison.app _ ≫ (M.reflectClasses h).component _ ≫
      opp.map ((M.classDiagram h).map (emitActive ((Collar.minus h).raw.obj ctx⟦a⟧))) :=
  joinReflect (M.toClasses_mirror h ((atUnit h).obj (geometricContext ctx⟦a⟧)))
    ((M.comparisonSpan h).classComparison.natural (PhaseChange.minus.pinch_active a))
    (PhaseChange.minus.pinch_emits (M.classDiagram h) a)

lemma reflectPoint_showcase :
    M.reflectPoint a ≫ opp.map ((M.comparisonSpan h).spatialComparison.app
        (geometricContext ctx⟦a.minus⟧)) =
      (M.comparisonSpan h).spatialComparison.app (geometricContext ctx⟦a⟧) ≫
      (R.mirror h).image.component ((projectAtUnit h).obj (geometricContext ctx⟦a⟧)) ≫
      opp.map ((HasObjectLabels.labelledDiagram (S.globalDiagram h)).map ((project_constantFamily_unit_preservesCuts h).active
            (PhaseChange.minus.pinch_active a))) :=
  joinReflect (M.toSpatial_mirror h ((atUnit h).obj (geometricContext ctx⟦a⟧)))
    ((M.comparisonSpan h).spatialComparison.natural (PhaseChange.minus.pinch_active a))
    rfl

private lemma completionReflect {A B C D E F G H I : DGCat}
    {n : A ⟶ opp.obj B} {p : A ⟶ C} {r : B ⟶ D} {d : C ⟶ opp.obj D}
    {w : D ⟶ H} [IsIso w] {w' : C ⟶ G}
    {u : A ⟶ E} {v : B ⟶ F} {i : E ⟶ G} {j : F ⟶ H}
    {a : G ⟶ opp.obj H} {b : E ⟶ opp.obj I} {c : I ⟶ F} {k : I ⟶ H}
    (shape : n ≫ opp.map v = u ≫ b ≫ opp.map c) (right : r ≫ w = v ≫ j)
    (left : p ≫ w' = u ≫ i) (bot : d ≫ opp.map w = w' ≫ a)
    (cut : i ≫ a = b ≫ opp.map k) (pin : c ≫ j = k) :
    n ≫ opp.map r = p ≫ d := by
  rw [← cancel_mono (opp.map w), assoc, ← opp.map_comp, right,
    opp.map_comp, ←assoc, shape]
  rw [assoc p, bot, ←assoc p, left, assoc, assoc, ←opp.map_comp, pin, assoc, cut]

lemma reflectPoint_present :
    M.reflectPoint a ≫ opp.map ((M.comparisonSpan h).toGeometricFiber a.minus) =
      (M.comparisonSpan h).toGeometricFiber a ≫ (R.mirror h).rev a.site :=
  completionReflect (M.reflectPoint_showcase a)
    ((M.comparisonSpan h).present_passage a.minus) ((M.comparisonSpan h).present_passage a)
    (passage_rev (R.mirror h) a.site)
    ((R.mirror h).image_map (representative_active a))
    (PhaseChange.minus.pinch_representative (HasObjectLabels.labelledDiagram (S.globalDiagram h)) a
      ((tight_minus h).active (representative_active a))
      ((tight_minus h).projects (representative_projects a)))

lemma reflectClosed_toClasses :
    M.reflectClosed a ≫ opp.map ((M.comparisonSpan h).toClasses a.minus) =
      (M.comparisonSpan h).toClasses a ≫ (M.reflectClasses h).component ctx⟦a⟧ ≫
      opp.map ((M.classDiagram h).map (emitActive ((Collar.minus h).raw.obj ctx⟦a⟧))) := by
  erw [toClasses_eq, opp.map_comp, reflectClosed_includeClosedFiber_assoc, reflectPoint_release,
      toClasses_eq, assoc]
  rfl

lemma reflectClosed_raw :
    M.reflectClosed a ≫ opp.map ((M.comparisonSpan h).toGeometric a.minus) =
      (M.comparisonSpan h).toGeometric a ≫ (R.mirror h).rev a.site := by
  erw [toGeometric_eq, opp.map_comp, reflectClosed_includeClosedFiber_assoc, reflectPoint_present,
      toGeometric_eq]
  exact (Category.assoc ..).symm

end EquivariantModel

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing
open ComparisonSpan

variable {S : PhasePair} {R : S.Reflection} {h : PhaseMode}

abbrev ClosedExpression.unphased {a : BoundaryColor h} (x : ClosedExpression a) :
    ClosedExpression a.forget :=
  x.switched .forget

namespace ComparisonSpan

lemma passage_pull (S : PhasePair) (s : PhasedSite h) :
    S.down s ≫ includeGeometricFiber _ _ =
      includeGeometricFiber _ s ≫ (S.erasing h).diagramArrow _ := by
  rw [includeGeometricFiber, S.down_enter_assoc]
  unfold PhasePair.forgetPhaseBackground
  erw [ForgetPhase.forgetPhase_enter_assoc (S.erasing h) (PhasedTangle.site s),
    ForgetPhase.fiberArrow_enter (S.erasing h) (vertex (PhasedTangle.site s))]
  rw [includeGeometricFiber, Category.assoc, Category.assoc]

end ComparisonSpan

namespace EquivariantModel
variable (M : EquivariantModel R) (a : BoundaryColor h)

def forgetPoint :
    (M.comparisonSpan h).pointDiagram.obj (geometricContext ctx⟦a⟧) ⟶
    (M.comparisonSpan .bare).pointDiagram.obj (geometricContext ctx⟦a.forget⟧) :=
  (M.forgetFamilyPhase h).app ((atUnit h).obj _) ≫
    (M.comparisonSpan .bare).pointDiagram.map (PhaseChange.forget.pinch_active a)

lemma forgetPoint_imprint (x : ClosedExpression a) :
    (M.forgetPoint a).obj ((M.comparisonSpan h).closedLabel x) =
      (M.comparisonSpan .bare).closedLabel x.unphased :=
  (congrArg
    ((M.comparisonSpan .bare).pointDiagram.map (PhaseChange.forget.pinch_active a)).obj
    (SplitDiagram.nullaryObject_natural (M.forgetFamilyPhase h) ((constantFamily_unit_preservesCuts h).blank _
          (ComparisonSpan.isEmpty_vacuum h))
      ((atUnit h).map (geometricArrow x)))).trans
    (PhaseChange.forget.imprint_switched (M.comparisonSpan .bare) x).symm

/-- Erasure in rod coordinates. -/
def forgetClosed :
    ((M.comparisonSpan h).closedFiber a).toCategory ⟶
      ((M.comparisonSpan .bare).closedFiber a.forget).toCategory :=
  DGCat.liftToInduced (A := (M.comparisonSpan .bare).pointDiagram.obj _)
    (M.comparisonSpan .bare).closedLabel
    ((M.comparisonSpan h).includeClosedFiber a ≫ M.forgetPoint a) ClosedExpression.unphased
    (fun x => M.forgetPoint_imprint a x)

@[reassoc]
lemma forgetClosed_includeClosedFiber :
    M.forgetClosed a ≫ (M.comparisonSpan .bare).includeClosedFiber a.forget =
      (M.comparisonSpan h).includeClosedFiber a ≫ M.forgetPoint a :=
  DGCat.liftToInduced_point ..

private lemma joinRects {A B C D E F : DGCat}
    {f : A ⟶ B} {g : B ⟶ C} {h : D ⟶ E} {k : E ⟶ F} {k' : E ⟶ F}
    {i : A ⟶ D} {j : B ⟶ E} {l : C ⟶ F}
    (x : i ≫ h = f ≫ j) (y : g ≫ l = j ≫ k)
    (z : k = k') :
    (f ≫ g) ≫ l = i ≫ h ≫ k' := by rw [assoc,y,←assoc,←x,assoc,z]

lemma forgetPoint_release :
    M.forgetPoint a ≫ (M.comparisonSpan .bare).classComparison.app _ =
      (M.comparisonSpan h).classComparison.app _ ≫ (M.forgetClassPhase h).app _ ≫
      (M.classDiagram .bare).map (emitActive ((forget h).raw.obj ctx⟦a⟧)) :=
  joinRects (M.toClasses_erase h ((atUnit h).obj (geometricContext ctx⟦a⟧)))
    ((M.comparisonSpan .bare).classComparison.natural (PhaseChange.forget.pinch_active a))
    (PhaseChange.forget.pinch_emits (M.classDiagram .bare) a)

lemma forgetPoint_showcase :
    M.forgetPoint a ≫ (M.comparisonSpan .bare).spatialComparison.app _ =
      (M.comparisonSpan h).spatialComparison.app _ ≫ (S.erasing h).diagramArrow _ ≫
      (HasObjectLabels.labelledDiagram (S.globalDiagram .bare)).map ((project_constantFamily_unit_preservesCuts .bare).active
          (PhaseChange.forget.pinch_active a)) :=
  joinRects (M.toSpatial_erase h ((atUnit h).obj (geometricContext ctx⟦a⟧)))
    ((M.comparisonSpan .bare).spatialComparison.natural (PhaseChange.forget.pinch_active a))
    rfl

private lemma completionRects {A B C D E F G H I : DGCat}
    {n : A ⟶ B} {p : A ⟶ C} {r : B ⟶ D} {d : C ⟶ D}
    {w : D ⟶ H} [IsIso w] {w' : C ⟶ G}
    {u : A ⟶ E} {v : B ⟶ F} {i : E ⟶ G} {j : F ⟶ H}
    {a : G ⟶ H} {b : E ⟶ I} {c : I ⟶ F} {k : I ⟶ H}
    (shape : n ≫ v = u ≫ b ≫ c) (right : r ≫ w = v ≫ j)
    (left : p ≫ w' = u ≫ i) (bot : d ≫ w = w' ≫ a)
    (cut : i ≫ a = b ≫ k) (pin : c ≫ j = k) :
    n ≫ r = p ≫ d := by
  rw [← cancel_mono w, assoc, right, ←assoc, shape]
  rw [assoc p, bot, ←assoc p, left, assoc, assoc, pin, assoc, cut]

lemma forgetPoint_present :
    M.forgetPoint a ≫ (M.comparisonSpan .bare).toGeometricFiber a.forget =
      (M.comparisonSpan h).toGeometricFiber a ≫ S.down a.site :=
  completionRects (M.forgetPoint_showcase a)
    ((M.comparisonSpan .bare).present_passage a.forget) ((M.comparisonSpan h).present_passage a)
    (passage_pull S a.site)
    ((S.erasing h).labelledDiagramArrow_natural (representative_active a))
    (PhaseChange.forget.pinch_representative (HasObjectLabels.labelledDiagram (S.globalDiagram .bare)) a
      ((tight_dim h).active (representative_active a)) ((tight_dim h).projects (representative_projects a)))

lemma forgetClosed_toClasses :
    M.forgetClosed a ≫ (M.comparisonSpan .bare).toClasses a.forget =
      (M.comparisonSpan h).toClasses a ≫ (M.forgetClassPhase h).app ctx⟦a⟧ ≫
      (M.classDiagram .bare).map (emitActive ((forget h).raw.obj ctx⟦a⟧)) := by
  erw [toClasses_eq, forgetClosed_includeClosedFiber_assoc, forgetPoint_release, toClasses_eq,
      assoc]
  rfl

lemma forgetClosed_raw :
    M.forgetClosed a ≫ (M.comparisonSpan .bare).toGeometric a.forget =
      (M.comparisonSpan h).toGeometric a ≫ S.down a.site := by
  erw [toGeometric_eq, forgetClosed_includeClosedFiber_assoc, forgetPoint_present, toGeometric_eq]
  exact (Category.assoc ..).symm

end EquivariantModel

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar.EquivariantModel

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
open EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R)
    {h : PhaseMode} {a b c : BoundaryColor h}

abbrev completeClosed (a : BoundaryColor h) :
    ((M.comparisonSpan h).closedFiber a).toCategory ⟶ (M.completedDiagram h).obj ctx⟦a⟧ :=
  (M.comparisonSpan h).toClasses a ≫ (M.completion h).app _

lemma completeClosed_morita (a : BoundaryColor h) : IsMoritaEquivalence (strict (M.completeClosed a)) := by
  rw [completeClosed, strict_comp]
  exact IsMoritaEquivalence.seq (morita_dk ((M.comparisonSpan h).dk_toClasses a))
    (morita_strict.mpr (M.morita_completion _ _))

lemma completeClosed_obj (s : ClosedExpression a) :
    (M.completeClosed a).obj s = (M.completedDiagram h).closedTermValue (c := a) s.erase :=
  SplitDiagram.nullaryObject_natural (M.completion h)
    (inferInstanceAs (IsEmpty (Fin 0))) (termArrow (c := a) s.erase)

abbrev completeClosedPair (a b : BoundaryColor h) :
    ((M.comparisonSpan h).pairFiber a b).toCategory ⟶ (M.completedDiagram h).obj ctx⟦a, b⟧ :=
  (M.comparisonSpan h).toClassesPair a b ≫ (M.completion h).app _

lemma completeClosedPair_morita (a b : BoundaryColor h) :
    IsMoritaEquivalence (strict (M.completeClosedPair a b)) := by
  rw [completeClosedPair, strict_comp]
  exact IsMoritaEquivalence.seq (morita_dk ((M.comparisonSpan h).dk_toClassesPair a b))
    (morita_strict.mpr (M.morita_completion _ _))

lemma fuse_completeClosed (t : BinaryExpression a b c) :
    (M.comparisonSpan h).binaryMap t ≫ M.completeClosed c =
      M.completeClosedPair a b ≫ (M.completedDiagram h).map t.erased := by
  rw [completeClosed, completeClosedPair, (M.comparisonSpan h).binaryMap_toClasses_assoc,
      Category.assoc,
    (M.completion h).natural t.erased]

open MonoidalCategory

lemma separate_completeClosed (a b : BoundaryColor h) :
    (M.comparisonSpan h).separate a b ≫ (M.completeClosed a ⊗ₘ M.completeClosed b) =
      M.completeClosedPair a b ≫ (M.completedDiagram h).splitPartition (ContextPartition.first a ctx⟦b⟧) := by
  rw [completeClosed, completeClosed, completeClosedPair, ← tensorHom_comp_tensorHom,
    (M.comparisonSpan h).separate_toClasses_assoc, Category.assoc]
  rw [SplitDiagram.splitPartition, ← (M.completion h).split]

variable (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)

abbrev toHull (a : BoundaryColor h) :=
  strict ((M.comparisonSpan h).toGeometric a) ≫ᵀ
    (H.hull (R.diskAction.C a.site)).inclusionFunctor.quasiFunctorClass

private lemma compareHull_exists (a : BoundaryColor h) :
    ∃ f : ((M.completedDiagram h).obj ctx⟦a⟧).bundled ⥤ₕ (H.hull (R.diskAction.C a.site)).category,
      strict (M.completeClosed a) ≫ᵀ f.quasiFunctorClass = M.toHull H a :=
  (M.completeClosed_morita a).extend (H.hull _).perfect _

def compareHull (a : BoundaryColor h) := (M.compareHull_exists H a).choose

lemma completion_comp_comparison (a : BoundaryColor h) :
    strict (M.completeClosed a) ≫ᵀ (M.compareHull H a).quasiFunctorClass = M.toHull H a :=
  (M.compareHull_exists H a).choose_spec

lemma compareHull_morita (a : BoundaryColor h) : IsMoritaEquivalence (M.compareHull H a).quasiFunctorClass :=
  (M.completeClosed_morita a).right (by
    rw [M.completion_comp_comparison]
    exact IsMoritaEquivalence.seq (morita_dk ((M.comparisonSpan h).dk_toGeometric a)) (morita_hull _))

lemma compareHull_mark (s : ClosedExpression a) :
    (H.hull (R.diskAction.C a.site)).category.Isomorphic
      ((M.compareHull H a).obj ((M.completedDiagram h).closedTermValue (c := a) s.erase))
      ((H.hull (R.diskAction.C a.site)).includeObj s.wire) := by
  rw [← M.completeClosed_obj]
  exact strict_isomorphic (M.completion_comp_comparison H a) s

private lemma fuse_raw (t : BinaryExpression a b c) :
    MarkedDG.strict ((M.comparisonSpan h).binaryMap t) ≫ MarkedDG.strict
      ((M.comparisonSpan h).toGeometric c) =
      MarkedDG.strict ((M.comparisonSpan h).separate a b) ≫
        (MarkedDG.strict ((M.comparisonSpan h).toGeometric a) ⊗ₘ MarkedDG.strict
            ((M.comparisonSpan h).toGeometric b)) ≫
        (R.diskAction.binaryOp t.two).markedMap := by
  rw [R.diskAction_binary_markedMap, ← (M.comparisonSpan h).separate_binaryAction, Category.assoc,
    (M.comparisonSpan h).binaryAction_toGeometric]

variable {H} {F : TangleOperad.PerfectAction H R.diskAction} {P : F.action.OperadLaws}

private lemma fuse_hullMap (fit : F.Comparison P) (t : BinaryExpression a b c) :
    strict ((M.comparisonSpan h).binaryMap t) ≫ᵀ M.toHull H c =
      strict ((M.comparisonSpan h).separate a b) ≫ᵀ
        (M.toHull H a).prod (M.toHull H b) ≫ᵀ (P.inducedFunctorTwo t.two).quasiFunctorClass := by
  unfold toHull
  let g : ((R.diskAction.C a.site).bundled.tensorProduct (R.diskAction.C b.site).bundled) ⥤ₕ
      (R.diskAction.C c.site).bundled := ⟨_, R.diskAction.binaryOp t.two⟩
  refine binary_extend
    (A := ((M.comparisonSpan h).closedFiber a).bundled)
    (B := ((M.comparisonSpan h).closedFiber b).bundled)
    (X' := (H.hull (R.diskAction.C a.site)).category)
    (Y' := (H.hull (R.diskAction.C b.site)).category)
    (g := g.quasiFunctorClass) ?_ ?_
  · exact congrArg QuasiFunctorClass.marked (M.fuse_raw t)

  · rw [← tensor_quasiFunctorClass]
    rw [← after_quasiFunctorClass, ← after_quasiFunctorClass]
    exact quasiFunctorClass_eq.mpr ⟨fit.binaryAlongHull _⟩

def hullComparison (fit : F.Comparison P) : HullComparison M.completedDiagram F P where
  read a := M.compareHull _ a
  fullyFaithful a := (M.compareHull_morita _ a).fullyFaithful
  essSurj a := (M.compareHull_morita _ a).ess (M.complete_singleton _ _ (Nat.card_fin 1))
  mark := M.compareHull_mark _
  two {h a b c} t :=
    binary_descend (M.completeClosedPair_morita a b) (M.completion_comp_comparison H a) (M.completion_comp_comparison H b)
      (M.completion_comp_comparison H c)
      (by rw [← strict_prod]; exact strict_rect (M.separate_completeClosed a b))
      (strict_rect (M.fuse_completeClosed t))
      (M.fuse_hullMap fit t)

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.Collar.EquivariantModel

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
open EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R)
    {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
      {F : TangleOperad.PerfectAction H R.diskAction} {P : F.action.OperadLaws}

abbrev forgetCompleted (h : PhaseMode) :
    M.completedDiagram h ⟶ (forget h).preservesSlots.toPreservesCuts.pullObj
      (M.completedDiagram .bare) :=
  M.forgetCompletedPhase h ≫ (forget h).formatted (M.completedDiagram .bare)

lemma forgetClosed_completeClosed {h : PhaseMode} (a : BoundaryColor h) :
    M.forgetClosed a ≫ M.completeClosed a.forget =
      M.completeClosed a ≫ (M.forgetCompleted h).app ctx⟦a⟧ := by
  rw [completeClosed, completeClosed, ← Category.assoc, M.forgetClosed_toClasses, forgetCompleted,
      SplitDiagram.comp_app, SubstitutionMap.formatted_app,
    Category.assoc, Category.assoc, Category.assoc, reassoc_of% M.completion_erase]
  rw [← (M.completion .bare).natural (TermContext.active_toNormalized _)]
  rfl

private lemma restrict_square (clear : F.ExtendsPhaseErasure R.forgetfulTransport)
    (s : PhasedSite .lifted) :
    strict (S.down s) ≫ᵀ (H.hull (R.diskAction.C s.forget)).inclusionFunctor.quasiFunctorClass =
      (H.hull (R.diskAction.C s)).inclusionFunctor.quasiFunctorClass ≫ᵀ
        (F.action.forgetPhase (TangleOperad.Color.ofBoundary s)).quasiFunctorClass := by
  let e : (R.diskAction.C s).bundled ⥤ₕ (R.diskAction.C s.forget).bundled :=
    ⟨_, R.forgetfulTransport.forgetPhase s⟩
  change e.quasiFunctorClass ≫ᵀ _ = _
  rw [clear s, ← after_quasiFunctorClass, ← after_quasiFunctorClass]
  exact quasiFunctorClass_eq.mpr ⟨(H.extendMap (R.forgetfulTransport.forgetPhase s)).comparison⟩

lemma forgetClosed_hullMap (clear : F.ExtendsPhaseErasure R.forgetfulTransport)
    (a : BoundaryColor .lifted) :
    strict (M.forgetClosed a) ≫ᵀ M.toHull H a.forget =
      M.toHull H a ≫ᵀ (F.action.forgetPhase (TangleOperad.Color.ofBoundary
            a.site)).quasiFunctorClass := by
  rw [toHull, toHull, ← QuasiFunctorClass.assoc, strict_rect (M.forgetClosed_raw a),
    QuasiFunctorClass.assoc, QuasiFunctorClass.assoc]
  exact congrArg _ (restrict_square clear a.site)

lemma hullComparison_dim (fit : F.Comparison P)
    (clear : F.ExtendsPhaseErasure R.forgetfulTransport) :
    (M.hullComparison fit).Dim (M.forgetCompleted .lifted) :=
  fun a => unary_descend (M.completeClosed_morita a)
    (M.completion_comp_comparison H a) (M.completion_comp_comparison H a.forget)
    (strict_rect (M.forgetClosed_completeClosed a)) (M.forgetClosed_hullMap clear a)

end

end OAI.Geometry.Skein.Collar.EquivariantModel
