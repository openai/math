import OAI.Geometry.ExoticSphere.Holonomy.SignedComparison
import OAI.Geometry.ExoticSphere.Holonomy.StrandComparison
import OAI.Geometry.ExoticSphere.Holonomy.SurfaceDiagram

/-!
Compatible extensions of the disk maps give a comparison at the annulus and a map on vacuum
endomorphisms.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open AtlasComparison OAI.CategoryTheory.DG.SplitDiagram Skein.EnhancedSewing
  OAI.CategoryTheory.GroupoidCoefficients Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK
set_option maxRecDepth 4000
set_option maxHeartbeats 80000

structure JetRealization (S : PhasePair) where
  comparison : AtlasComparison SurfaceContexts.jetPaths (cylinderDiagram S .lifted)
  key : ReflectionSign
  reflectionEquivariant (s : annulusAtlas.Decomposable) :
    ReflectionEquivariant (jetReflection annularReflections.withDisk s.withDisk key)
      (restrictedAction annularReflections.withDisk s.withDisk (cylinderDiagram S .lifted)) (comparison.map s)

namespace JetRealization
variable {S : PhasePair} (g : JetRealization S)

def ofComparison {Y : SplitDiagram SurfaceContexts DGCat} (inc : Y ⟶ cylinderDiagram S .lifted)
    (l : AtlasComparison SurfaceContexts.jetPaths Y)
    (key : ReflectionSign) (h : ∀ s : annulusAtlas.Decomposable,
      ReflectionEquivariant (jetReflection annularReflections.withDisk s.withDisk key)
        (restrictedAction annularReflections.withDisk s.withDisk Y) (l.map s)) : JetRealization S where
  comparison := l.comp (.strict inc)
  key := key
  reflectionEquivariant s := ReflectionEquivariant.comp _ _ _ (h s) (reflectionAction_equivariant _ _ inc)

variable {F G : ProductChart} (t : F.Decomposable) (v : G.Decomposable)

def mapEnd :
    DerivedHom (functionAlgebra jetGroupSplitting (SurfaceContexts.pathFiber t))
      ((cylinderDiagram.emptyBoundaryFiber S .lifted F.cylinder).endAlgebra emptyTangle) :=
  (g.comparison.diskComparison jetPathsFingertip (cylinderDiagram.roots S .lifted) t :)

lemma charge_eq_widthMap {A : Atlas} (s : A.Decomposable) (i : A.withDisk.Label) :
    g.comparison.comparisonAt jetPathsFingertip (cylinderDiagram.roots S .lifted) s i =
      g.mapEnd (s.withDisk i) :=
  comparisonAt_eq_diskComparison ..

lemma by_seal :
    g.comparison.diskComparison jetPathsFingertip (cylinderDiagram.roots S .lifted) t ≫
      ho (cylinderDiagram.evaluationOnEnd S .lifted t) = g.mapEnd t := by
  rw [cylinderDiagram.evaluationOnEnd_eq, ho_id]; exact _root_.CategoryTheory.Category.comp_id _

variable (R : S.Reflection)

private theorem post (f : FiberEmbedding F.surface G.surface)
    (a : functionAlgebra jetGroupSplitting (SurfaceContexts.pathFiber t) ⟶
        functionAlgebra jetGroupSplitting (SurfaceContexts.pathFiber v))
    (e : g.comparison.diskComparison jetPathsFingertip (cylinderDiagram.roots S .lifted) t ≫
      ho ((cylinderDiagram.roots S .lifted).endAlgebra.map (SurfaceContexts.active_placement t v f)) =
      ho a ≫ g.comparison.diskComparison jetPathsFingertip (cylinderDiagram.roots S .lifted) v) :
    DerivedBimodule.quasiFunctorClass (ho a ≫ g.mapEnd v) = DerivedBimodule.quasiFunctorClass
      (g.mapEnd t) ≫ₜ (R.diskAction.post .lifted _ _ (into F G f)).algebraClass := by
  rw [cylinderDiagram.mapEnd_denotes .lifted R _ _ _, ← DerivedBimodule.quasiFunctorClass_comp,
    ← by_seal, ← by_seal, ← _root_.CategoryTheory.Category.assoc, ← e, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc,
    ← ho_comp, cylinderDiagram.toe_evaluationOnEnd, ho_comp]

lemma natural (f : DirectEmbedding F G) :
    DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.send jetGroupSplitting
          (SurfaceContexts.placementPaths t v f.toFiberEmbedding)) ≫ g.mapEnd v) =
      DerivedBimodule.quasiFunctorClass (g.mapEnd t) ≫ₜ
        (R.diskAction.post .lifted _ _ f.toCylinderPlacement).algebraClass := by
  apply JetRealization.post g t v R f.toFiberEmbedding
  rw [← jetPaths_toe]
  exact AtlasComparison.natural ..

lemma reflection (s : torus.Decomposable) :
    DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.mapScaled jetGroupSplitting
          (SurfaceContexts.placementPaths s s annulusReflection.reflection) g.key.unit) ≫
        g.mapEnd s) =
      DerivedBimodule.quasiFunctorClass (g.mapEnd s) ≫ₜ (R.diskAction.post .lifted _ _
          (into torus torus annulusReflection.reflection)).algebraClass := by
  apply JetRealization.post
  have e := g.comparison.reflection jetPathsFingertip (cylinderDiagram.roots S .lifted)
    (singletonAtlas_decomposable s) annularReflections.withDisk (g.reflectionEquivariant _) (annulusAtlas.send ())
  rw [swirl_jetReflection, swirl_reflectionMap] at e
  exact e

end JetRealization
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open AtlasComparison OAI.CategoryTheory.DG.SplitDiagram Skein.EnhancedSewing AnnularWords
  OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
  Skein.SpatialAlgebra PlacementComparison
attribute [local instance] DGCat.relativeDK
set_option maxRecDepth 4000
set_option maxHeartbeats 80000

namespace JetRealization

lemma mapClass_of_commutes {I K : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory K} {i : I} {j : K}
    (f : A.indexed ⟶ B.indexed)
    (w : DerivedHom (A.endAlgebra i) (B.endAlgebra j)) (u : (A.endAlgebra i).cohomHom () ())
    (e : namedMap w ≫ endInclusion B j = endInclusion A i ≫ f) :
    f.monoidMap (ArrowMonoid.tag (i := i) (j := i) u) =
      ArrowMonoid.tag (i := j) (j := j) ((DerivedBimodule.quasiFunctorClass w).onCohomology u) := by
  have h := congrArg (fun f => f.monoidMap (ArrowMonoid.tag (i := ()) (j := ()) u)) e
  rw [MarkedDG.comp_monoidMap, MarkedDG.comp_monoidMap, MarkedDG.Hom.monoidMap_tag,
      MarkedDG.Hom.monoidMap_tag,
    namedMap_map, endInclusion_map, MarkedDG.Hom.monoidMap_tag (endInclusion A i), endInclusion_map] at h
  exact h.symm

@[reassoc] lemma markerInclusion_comp {S : PhasePair} {Y : SplitDiagram SurfaceContexts DGCat}
    (inc : Y ⟶ cylinderDiagram S .lifted)
    (y : Pointing Y) {F : ProductChart} (t : F.Decomposable) :
    namedMap (ho ((y.endAlgebraMap (cylinderDiagram.roots S .lifted) inc).app
          (SurfaceContexts.singleContext t)) ≫
      ho (cylinderDiagram.evaluationOnEnd S .lifted t)) ≫ endInclusion (cylinderDiagram.emptyBoundaryFiber S .lifted F.cylinder) emptyTangle =
    markerInclusion (y.pointed.obj (SurfaceContexts.singleContext t)) ≫
      MarkedDG.strict (inc.app (SurfaceContexts.singleContext t)) ≫ MarkedDG.strict
        (cylinderDiagram.evaluate S .lifted t) := by
  rw [namedMap_comp, assoc, cylinderDiagram.evaluationOnEnd_spur]
  exact (namedMap_endInclusion_assoc ((y.map (cylinderDiagram.roots S .lifted) inc).app
        (SurfaceContexts.singleContext t))
    (MarkedDG.strict (cylinderDiagram.evaluate S .lifted t)) :)

variable {Y : Marked .lifted}

theorem read_disk_composite {R : PhasedCategories} {b : CylinderOps}
    {D : AnnularModelAt R b models .lifted}
    {c : StandardLabels .lifted} (m : MarkedComparison c.band Y)
    {lift : WireTransport R .lifted} (d : SurfaceRealization Y D lift)
    {r : HolonomyReader D} (song : ReadsComparison m d r)
    (l : AtlasComparison (SurfaceContexts.framePaths .lifted) Y.base)
    (y : Pointing Y.base) {F : ProductChart} (t : F.Decomposable)
    (eq : l.map (singletonAtlas_decomposable t) = Holonomy.forgetLabels
        (m.atlasMap (singletonAtlas_decomposable t) (singletonAtlas F).base))
    (w : DerivedHom (y.endAlgebra.obj (SurfaceContexts.singleContext t))
        ((R.emptyBoundaryCategory .lifted F.cylinder).endAlgebra emptyTangle))
    (e : namedMap w ≫ endInclusion (R.emptyBoundaryCategory .lifted F.cylinder) emptyTangle =
       markerInclusion (y.pointed.obj (SurfaceContexts.singleContext t)) ≫ d.toCylinder t)
    (ρ : LocalSystem F.surface.X) (v : Homology .lifted (X :=
          SurfaceContexts.pathFiber t) .empty .empty) :
    r.read ρ (.vac D F) (.vac D F)
      ((DerivedBimodule.quasiFunctorClass (l.diskComparison framePathsFingertip y t ≫
              w)).onCohomology v) =
      MatrixEvaluation.evalClass .lifted (pathRepresentation t ρ) v := by
  rw [DerivedBimodule.quasiFunctorClass_comp,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_onCohomology]
  let s := singletonAtlas_decomposable t
  have h :=
    mapClass_of_commutes (d.toCylinder t) w ((DerivedBimodule.quasiFunctorClass
          (l.diskComparison framePathsFingertip y t)).onCohomology v) e
  refine PlacementComparison.ReadsComparison.read_vacuum m d song s (singletonAtlas F).base
    ((singletonAtlas F).send ()) ρ v _ ?_ h
  rw [AtlasComparison.diskComparison, AtlasComparison.comparisonAt, eq]
  exact (MarkedDiagram.representsImage_vacant _ (diskObject ((singletonAtlas F).send ()))
    (P := localWide s (singletonAtlas F).base c.band) (Q := localWide s (singletonAtlas F).base Y)
    (framePathsFingertip.pull (atlasInclusion s.withDisk)) (y.pull (atlasInclusion s.withDisk)) (m.atlasMap s _) v :)

variable {S : PhasePair} {R : S.Reflection} {b : CylinderOps}
  {D : AnnularModelAt R.diskAction b models .lifted}
  (inc : Y.base ⟶ cylinderDiagram S .lifted)
  (l : AtlasComparison SurfaceContexts.jetPaths Y.base) (key : ReflectionSign)
  (follow : ∀ s : annulusAtlas.Decomposable, ReflectionEquivariant
      (jetReflection annularReflections.withDisk s.withDisk key)
    (restrictedAction annularReflections.withDisk s.withDisk Y.base) (l.map s))
  {c : StandardLabels .lifted} (m : MarkedComparison c.band Y)
  (agree : ∀ {A : Atlas} (s : A.Decomposable) (k : A.Key),
    ho (jetPathMap s.withDisk) ≫ l.map s = Holonomy.forgetLabels (m.atlasMap s k))
  {lift : WireTransport R.diskAction .lifted} (d : SurfaceRealization Y D lift)
  (room : ∀ {F : ProductChart} (t : F.Decomposable), d.toCylinder t =
    MarkedDG.strict (inc.app (SurfaceContexts.singleContext t)) ≫ MarkedDG.strict (cylinderDiagram.evaluate S .lifted t))
  {r : HolonomyReader D}

include agree room in
theorem read_disk_lift (song : ReadsComparison m d r) {F : ProductChart} (t : F.Decomposable)
    (ρ : LocalSystem F.surface.X) (v : Homology .lifted (X :=
          SurfaceContexts.pathFiber t) .empty .empty) :
    r.read ρ (.vac D F) (.vac D F)
      ((DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.extendGroup jetGroupSplitting
              (SurfaceContexts.pathFiber t)) ≫
        (ofComparison inc l key follow).mapEnd t)).onCohomology v) =
    MatrixEvaluation.evalClass .lifted (pathRepresentation t ρ) v := by
  let A := singletonAtlas F
  let s := singletonAtlas_decomposable t
  let k := A.base
  let i := A.send ()
  let y := Y.base.pointing

  let rose := (AtlasComparison.strict SurfaceContexts.jetPathMap).comp l
  let first := rose.comparisonAt framePathsFingertip y s i
  let second :=
    ho ((y.endAlgebraMap (cylinderDiagram.roots S .lifted) inc).app (SurfaceContexts.singleContext t)) ≫
    ho (cylinderDiagram.evaluationOnEnd S .lifted t)
  have pay_eq :
      ho (FunctionAlgebra.extendGroup jetGroupSplitting (SurfaceContexts.pathFiber t)) ≫
        (ofComparison inc l key follow).mapEnd t =
      first ≫ second := by
    unfold first rose second
    rw [AtlasComparison.charge_comp _ _ jetPathsFingertip, charge_strict, framePaths_jetPathMap,
        assoc, ← by_seal]
    congr 1
    have e := l.charge_comp jetPathsFingertip y (cylinderDiagram.roots S .lifted) s (.strict inc) i
    rw [charge_strict] at e
    exact (congrArg (· ≫ ho (cylinderDiagram.evaluationOnEnd S .lifted t)) e).trans (assoc ..)

  rw [pay_eq]
  refine read_disk_composite m d song rose y t (agree s k) second ?_ ρ v
  rw [room]
  exact (markerInclusion_comp inc y t :)

end JetRealization
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing AnnularWords
attribute [local instance] DGCat.relativeDK
set_option maxRecDepth 4000
set_option maxHeartbeats 70000
set_option genInjectivity false

abbrev balancedWord := Word .lifted

structure ClassicalComparison {P U V : CategoryTheory.BigradedDG.Morita.IndexedCategory
      balancedWord} (goal : CategoryTheory.BigradedDG.Morita.QuasiFunctor P U id)
    (enter : CategoryTheory.BigradedDG.Morita.QuasiFunctor U V id)
    {C : CategoryTheory.BigradedDG.Morita.DGAlgebra} (q : DerivedHom C
        (V.endAlgebra Word.nil)) where
  classical : CategoryTheory.BigradedDG.Morita.IndexedCategory balancedWord
  compare : CategoryTheory.BigradedDG.Morita.QuasiFunctor classical V id
  diskMap : CategoryTheory.BigradedDG.Morita.QuasiFunctor P classical id
  onDisk : Nonempty ((diskMap.compose compare).MarkedIso (goal.compose enter))
  identification : Ho.of C ≅ Ho.of (classical.endAlgebra Word.nil)
  represents : DerivedBimodule.Represents (identification.inv ≫ q) (compare.endAt Word.nil)

namespace ClassicalComparison
variable {A : Atlas} {k : A.Key}

abbrev headDisk (k : A.Key) := (morningAtlasContexts A k).obj diskMarking.one

abbrev mark (k : A.Key) := (morningAtlasContexts A k).obj ∘ phasedWordLabel

abbrev markDisk (k : A.Key) (w : balancedWord) : MarkedDiagram.Spot (mark k) (headDisk k) :=
  MarkedDiagram.widen phasedWordLabel (includeDisk A k) (wordLabel diskMarking.one w)

variable {X Y : MarkedDiagram (mark k)}

abbrev diskInclusion (X : MarkedDiagram (mark k)) :
    (markedWords (diskRestriction X)).indexed ⟶ (X.base.obj (headDisk k)).marked :=
  (MarkedDiagram.watch _ _).inclusion (markDisk k) X

lemma mapMarks_diskInclusion (d : DerivedHom X Y) :
    mapMarkedWords (restrictMarks d) =
      (MarkedDiagram.watch (mark k) (headDisk k)).mapMarked (markDisk k) d :=
  wordEvaluation.mapMarked_pull (wordLabel diskMarking.one)
    (MarkedDiagram.derives_pull phasedWordLabel (includeDisk A k)) d

variable {t : AtlasContexts A.withDisk} {p : headDisk k ⟶ t} (h : Active p)

def post (w : balancedWord) : MarkedDiagram.Spot (mark k) t :=
  MarkedDiagram.transport (mark k) h (markDisk k w)

lemma post_diskLabel : post h Word.nil = MarkedDiagram.vacant _ _ := by
  rw [post, markDisk, diskMark_diskLabel, MarkedDiagram.widen_vacant]
  exact (MarkedDiagram.vacant_eq_transport _ h).symm

abbrev markedEvaluation (k : A.Key) (t : AtlasContexts A.withDisk) := MarkedDiagram.watch (mark k) t

abbrev markedDiagram (X : MarkedDiagram (mark k)) :=
  (markedEvaluation k t).fullSubcategory (post h) X

abbrev edge (X : MarkedDiagram (mark k)) := (markedEvaluation k t).inclusion (post h) X

abbrev mapMarks (d : DerivedHom X Y) := (markedEvaluation k t).mapMarked (post h) d

lemma ties :
    (markedEvaluation k _).Matches (markedEvaluation k _) (markDisk k) (post h)
      (MarkedDiagram.act _ h) id :=
  (markedEvaluation k _).move_matches ..

def point (X : MarkedDiagram (mark k)) :
    (markedWords (diskRestriction X)).indexed ⟶ (markedDiagram h X).indexed :=
  (ties h).arrow X

@[reassoc]
lemma point_edge (X : MarkedDiagram (mark k)) :
    point h X ≫ edge h X =
      diskInclusion X ≫ MarkedDG.strict (X.base.map h) :=
  ((ties h).arrow_inclusion X).symm

@[reassoc]
lemma point_mapMarks (d : DerivedHom X Y) :
    point h X ≫ mapMarks h d = mapMarkedWords (restrictMarks d) ≫ point h Y := by
  rw [mapMarks_diskInclusion]
  exact ((ties h).natural d).symm

private lemma exists_liftNamed {S T : MarkedDG} (a : S ⟶ T) (f : S.Obj → T.Obj) (e : a.obj = f) :
    ∃ b : CategoryTheory.BigradedDG.Morita.QuasiFunctor S.dg T.dg f, b.markedMap = a := by
  subst f; exact ⟨_, MarkedDG.rep_marked a⟩

variable {P U W : CategoryTheory.BigradedDG.Morita.IndexedCategory balancedWord}

lemma exists_compatible_lift
    (enter : CategoryTheory.BigradedDG.Morita.QuasiFunctor U W id)
    (badge : (markedWords (diskRestriction Y)).indexed ⟶ U.indexed)
    (id : badge.obj = _root_.id)
    {J : MarkedDG} (leg : (Y.base.obj t).marked ⟶ J)
    (via : W.indexed ⟶ J) (ff : MarkedDG.QuasiFullyFaithful via)
    (align : diskInclusion Y ≫ MarkedDG.strict (Y.base.map h) ≫ leg =
      badge ≫ enter.markedMap ≫ via) :
    ∃ a : (markedDiagram h Y).indexed ⟶ W.indexed,
      a.obj = _root_.id ∧ a ≫ via = edge h Y ≫ leg ∧
        point h Y ≫ a = badge ≫ enter.markedMap := by
  have e : point h Y ≫ edge h Y ≫ leg = badge ≫ enter.markedMap ≫ via :=
    (point_edge_assoc h Y leg).trans align
  have at_leg (i : balancedWord) : (edge h Y ≫ leg).obj i = via.obj i := by
    have := congrArg (fun f => f.obj i) e
    exact this.trans (congrArg via.obj (congrFun id i))
  refine ⟨ff.lift _ _root_.id at_leg, rfl, ff.lift_comp .., ?_⟩
  exact ff.cancel (fun i => (congrFun id i).symm) (by rw [assoc, ff.lift_comp, e, assoc])

variable (x : Pointing X.base) (y : Pointing Y.base)

open OAI.CategoryTheory.DG.SplitDiagram MarkedDiagram

def strike (goal : CategoryTheory.BigradedDG.Morita.QuasiFunctor P U id)
    (enter : CategoryTheory.BigradedDG.Morita.QuasiFunctor U W id)
    (badge : (markedWords (diskRestriction Y)).indexed ⟶ U.indexed)
    (bd : badge.obj = id)
    (d : DerivedHom X Y) (cinch : ComparisonLift (restrictMarks d) badge goal.markedMap)
    {J : MarkedDG} (leg : (Y.base.obj t).marked ⟶ J)
    (via : W.indexed ⟶ J) (ff : MarkedDG.QuasiFullyFaithful via)
    (align : diskInclusion Y ≫ MarkedDG.strict (Y.base.map h) ≫ leg =
      badge ≫ enter.markedMap ≫ via)
    (w : DerivedHom (y.endAlgebra.obj t) (W.endAlgebra Word.nil))
    (song : namedMap w ≫ endInclusion W Word.nil ≫ via =
      markerInclusion (y.pointed.obj t) ≫ leg)
    (q : DerivedHom (x.endAlgebra.obj t) (W.endAlgebra Word.nil))
    (eq : q = derivedEval t (x.derivedEnd y (forgetLabels d)) ≫ w) :
    ClassicalComparison goal enter q := by
  have shift := exists_compatible_lift h enter badge bd leg via ff align
  let a := shift.choose
  have ha : a.obj = id := shift.choose_spec.1
  have ac : a ≫ via = _ := shift.choose_spec.2.1
  have pa : _ ≫ a = _ := shift.choose_spec.2.2
  have u := exists_liftNamed (mapMarks h d ≫ a) id ha
  let compare := u.choose
  have ec : compare.markedMap = _ := u.choose_spec
  have v := exists_liftNamed (cinch.lift ≫ point h X) id cinch.objects_fixed
  let spot := v.choose
  have es : spot.markedMap = _ := v.choose_spec
  let i := endObjectIso (mark k) t (ClassicalComparison.post h) Word.nil (post_diskLabel h) x
  refine ⟨markedDiagram h X, compare, spot, ?_, i, ?_⟩
  · apply MarkedDG.marked_eq.mp
    change spot.markedMap ≫ compare.markedMap = goal.markedMap ≫ enter.markedMap
    rw [es, ec, assoc, point_mapMarks_assoc, pa, ← assoc _ badge, ← assoc, cinch.commutes]
  · apply denotes_endAt.mpr
    have b :
        namedMap w ≫ endInclusion W Word.nil =
        labelInclusion (mark k) t (ClassicalComparison.post h) Word.nil (post_diskLabel h) y ≫ a := by
      refine ff.cancel (fun _ => (congrFun ha Word.nil).symm) ?_
      rw [assoc, assoc, song, ac]
      exact (branchlet_edge_assoc _ _ _ _ _ y leg).symm
    have bs :=
      branchlet_square (mark k) t (ClassicalComparison.post h) Word.nil (post_diskLabel h) x y d
    change namedMap (derivedEval t (x.derivedEnd y (forgetLabels d))) ≫ _ =
      _ ≫ mapMarks h d at bs
    change namedMap (i.inv ≫ q) ≫ endInclusion W Word.nil = _ ≫ compare.markedMap
    rw [ec, eq, namedMap_comp, namedMap_comp, assoc, assoc, b, ← assoc (namedMap (derivedEval t _)),
        bs,
      labelInclusion, assoc, assoc, ← assoc, ← namedMap_comp]
    erw [i.inv_hom_id, namedMap_id, id_comp]

end ClassicalComparison
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram AtlasComparison Skein.EnhancedSewing AnnularWords
  Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 90000

namespace ClassicalComparison

section
variable {I J K L : Type} {X : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
  {Y : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
  {f : I → J}

private def alter (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y f) (p : I → J)
    (e : ∀ i, f i = p i) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y p where
  bimodule := F.bimodule
  mark i := Eq.mp (congrArg (F.bimodule.cohomology i) (e i)) (F.mark i)
  degree_mark := by cases funext e; exact F.degree_mark
  universal := by cases funext e; exact F.universal

private lemma alter_named (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y f) (p : I → J)
    (e : ∀ i, f i = p i) :
    (alter F p e).markedMap = F.markedMap := by cases funext e; rfl

lemma sub_align (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y f) (s : K → I) (t : L → J)
    (g : K → L)
    (e : ∀ k, f (s k) = t (g k)) :
    (F.sub s t g e).markedMap ≫ (Y.inclusion t).markedMap =
      (X.inclusion s).markedMap ≫ F.markedMap :=
  (MarkedDG.post (F.sub s t g e) (Y.inclusionFunctor t) (alter (F.res (X.inclusionFunctor s)) _ e)
    (.refl _) (fun _ => CategoryTheory.BigradedDG.Morita.Zigzag.refl_cohomMap _)).trans
    ((alter_named ..).trans (MarkedDG.res_marked ..))

end

variable {S : PhasePair} {F : ProductChart} {Y : SplitDiagram SurfaceContexts DGCat}
    (inc : Y ⟶ cylinderDiagram S .lifted) (R : S.Reflection)

abbrev restrictedInclusion (t : F.Decomposable) :
    (Y.obj (SurfaceContexts.singleContext t)).marked ⟶
      (cylinderDiagram.emptyBoundaryFiber S .lifted F.cylinder).indexed :=
  MarkedDG.strict (inc.app (SurfaceContexts.singleContext t)) ≫ MarkedDG.strict
    (cylinderDiagram.evaluate S .lifted t)

lemma leg_strip (s : torus.Decomposable) :
    MarkedDG.strict (Y.map (SurfaceContexts.active_placement disk_decomposable s
          strip.toFiberEmbedding)) ≫ restrictedInclusion inc s =
      restrictedInclusion inc disk_decomposable ≫
        (R.diskAction.unaryPlacementAction .lifted _ _ models.annulusInTorus.strip).markedMap := by
  have sq :=
    congrArg MarkedDG.strict (inc.natural (SurfaceContexts.active_placement disk_decomposable s
          strip.toFiberEmbedding))
  rw [MarkedDG.strict_comp, MarkedDG.strict_comp] at sq
  unfold restrictedInclusion
  rw [← assoc, sq, assoc, assoc, cylinderDiagram.placement_comp_evaluate (R := R)]
  rw [← toCylinderPlacement_strip]

variable (c : WordRealization .lifted models.annulus)

abbrev transportedWords := onTorus models.annulusInTorus R.diskAction c

abbrev diskWords := WordAppend R.diskAction c

abbrev annularWords := WordAppend R.diskAction (transportedWords R c)

abbrev enterAnnulus := models.annulusInTorus.enter R.diskAction c

abbrev inWire :
    (diskWords R c).indexed ⟶ (cylinderDiagram.emptyBoundaryFiber S .lifted disk.cylinder).indexed :=
  ((R.diskAction.emptyBoundaryCategory .lifted disk.cylinder).inclusion c.obj).markedMap

abbrev outWire :
    (annularWords R c).indexed ⟶ (cylinderDiagram.emptyBoundaryFiber S .lifted torus.cylinder).indexed :=
  ((R.diskAction.emptyBoundaryCategory .lifted torus.cylinder).inclusion
      (transportedWords R c).obj).markedMap

lemma enterAnnulus_wire :
    (enterAnnulus R c).markedMap ≫ outWire R c =
      inWire R c ≫ (R.diskAction.unaryPlacementAction .lifted _ _ models.annulusInTorus.strip).markedMap :=
  sub_align ..

lemma outWire_ff : MarkedDG.QuasiFullyFaithful (outWire R c) := by
  intro i j
  unfold outWire
  erw [funext (MarkedDG.marked_map _), funext
      ((R.diskAction.emptyBoundaryCategory .lifted torus.cylinder).inclusion_apply _)]
  exact Function.bijective_id

lemma outWire_spur :
    endInclusion (annularWords R c) Word.nil ≫ outWire R c =
      endInclusion (cylinderDiagram.emptyBoundaryFiber S .lifted torus.cylinder) emptyTangle :=
  (MarkedDG.strict_comp _ _).symm

variable (k : annulusAtlas.Key)
  (s : torus.Decomposable)

abbrev extendedAtlas (s : torus.Decomposable) := (singletonAtlas_decomposable s).withDisk

abbrev endSlot := diskObject (annulusAtlas.send ())

theorem active :
    Active (AtlasContexts.unaryPlacement (annulusAtlas.start k) (annulusAtlas.send ()) strip) :=
  AtlasContexts.active_unaryPlacement _ _ _

variable {P : CategoryTheory.BigradedDG.Morita.IndexedCategory balancedWord}

def transportAlongLabels
    (goal : CategoryTheory.BigradedDG.Morita.QuasiFunctor P (diskWords R c) id)
    (xm : ∀ i, ((jetPaths (extendedAtlas s)).obj (mark k i)).Obj)
    (ym : ∀ i, ((restrictToAtlas (extendedAtlas s) Y).obj (mark k i)).Obj)
    (d : DerivedHom (MarkedDiagram.mk _ xm) (MarkedDiagram.mk _ ym))
    (badge : (markedWords (diskRestriction (MarkedDiagram.mk _ ym))).indexed ⟶
        (diskWords R c).indexed)
    (bd : badge.obj = id)
    (cinch : ComparisonLift (restrictMarks d) badge goal.markedMap)
    (align : diskInclusion (MarkedDiagram.mk _ ym) ≫ restrictedInclusion inc disk_decomposable =
        badge ≫ inWire R c)
    (g : Holonomy.JetRealization S)
    (agree : g.comparison.map (singletonAtlas_decomposable s) =
      forgetLabels d ≫ ho ((atlasRestriction _).map inc)) :
    ClassicalComparison goal (enterAnnulus R c) (g.mapEnd s) := by
  let x := jetPathsFingertip.pull (atlasInclusion (extendedAtlas s))
  let y := Y.pointing
  let w :=
    ho ((y.endAlgebraMap (cylinderDiagram.roots S .lifted) inc).app (SurfaceContexts.singleContext s)) ≫
    ho (cylinderDiagram.evaluationOnEnd S .lifted s)
  refine strike (X := MarkedDiagram.mk _ xm) (Y := MarkedDiagram.mk _ ym) (active k) x
    (y.pull (atlasInclusion (extendedAtlas s))) goal (enterAnnulus R c) badge bd d cinch
    (restrictedInclusion inc s) (outWire R c) (outWire_ff R c) ?_ w ?_ (g.mapEnd s) ?_
  · change diskInclusion (MarkedDiagram.mk _ ym) ≫ MarkedDG.strict
      (Y.map (SurfaceContexts.active_placement disk_decomposable s strip.toFiberEmbedding)) ≫
      restrictedInclusion inc s = _
    rw [leg_strip (R := R), ← assoc, align, assoc, enterAnnulus_wire]
  · rw [outWire_spur]
    exact (JetRealization.markerInclusion_comp inc y s :)
  · rw [← JetRealization.by_seal, AtlasComparison.diskComparison, comparisonAt, agree]
    rw [Pointing.derivedEnd_comp _ (y.pull (atlasInclusion (extendedAtlas s))), HoAction.comp,
        assoc,
      Pointing.derivedEnd_ho, derivedEval_ho]
    rfl

end ClassicalComparison
end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! Producing `ClassicalComparison` from compatible disk arrows and their extensions. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra
  ClassicalComparison OAI.CategoryTheory.GroupoidCoefficients
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 90000

theorem ComparisonCospan.liftsMarkedIso
    {J : Type} [SmallCategory J] [HasProjections J] {I : Type} (r : I → J)
    {X Y : SplitDiagram J DGCat} (b : ComparisonCospan X Y) (w : WeakEq b.left) :
    LiftsMarkedIso r b.send :=
  LiftsMarkedIso.comp (LiftsMarkedIso.of_we r w) (LiftsMarkedIso.of_inv_we r b.right_we)

variable {A : Atlas} (s : A.Decomposable) (k : A.Key)

lemma liftsMarkedIso_restrictToAtlasIncludeDisk (X : SplitDiagram SurfaceContexts DGCat) :
    LiftsMarkedIso phasedWordLabel (restrictToAtlasIncludeDisk s k X).arrow :=
  LiftsMarkedIso.of_we phasedWordLabel (WeakEq.id (restrictToAtlas diskAtlas_decomposable X))

abbrev underlyingDiagram (Y : SplitDiagram SurfaceContexts DGCat) :=
  (includeDirect_preservesCuts diskReflections).pullObj (reflectedDiagram diskReflections diskAtlas_decomposable Y)

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [AdmitsExtension DGCat]

section
variable {k} {X : SplitDiagram (AtlasContexts A.withDisk) DGCat} {U : MarkedDiagram phasedWordLabel}
  {V : MarkedDiagram (mark k)}

structure MarkedRestriction (b : DerivedHom ((includeDisk A k).pullObj X) U.base)
    (d : DerivedHom U (diskRestriction V)) (g : DerivedHom X V.base) where
  x : ∀ i, (X.obj (mark k i)).Obj
  i : DerivedHom (diskRestriction (MarkedDiagram.mk X x)) U
  iso : IsIso i
  cover : Holonomy.forgetLabels i = b
  e : DerivedHom (MarkedDiagram.mk X x) V
  eq : Holonomy.forgetLabels e = g
  square : restrictMarks e = i ≫ d

lemma markedRestriction
    (wx : ExtendedFromDisk A X.activeCat) (wy : ExtendedFromDisk A V.base.activeCat)
    {b : DerivedHom ((includeDisk A k).pullObj X) U.base}
    {d : DerivedHom U (diskRestriction V)} {g : DerivedHom X V.base}
    (amber : LiftsMarkedIso phasedWordLabel b)
    (h : (includeDisk A k).derivedPull g = b ≫ Holonomy.forgetLabels d) :
    Nonempty (MarkedRestriction b d g) := by
  obtain ⟨x, i, iso, eq⟩ := amber U.label
  let W := MarkedDiagram.mk (r := mark k) X x
  obtain ⟨e, he⟩ :=
    (bijective_pull_map phasedWordLabel k (X := W) (Y := V) wx wy.prism_local).2 (i ≫ d)
  refine ⟨⟨x, i, iso, eq, e, ?_, he⟩⟩
  apply (bijective_transport_map k wx wy.prism_local).1
  rw [h, ← forgetLabels_disk, show restrictMarks e = _ from he, forgetLabels_comp, eq]

end

lemma ring_out {X Y : SplitDiagram SurfaceContexts DGCat} {U : MarkedDiagram phasedWordLabel}
    (wy : ExtendedFromDisk A (restrictToAtlas s.withDisk Y).activeCat)
      (wx : ExtendedFromDisk A (restrictToAtlas s.withDisk X).activeCat)
    (p : DerivedHom (restrictToAtlas diskAtlas_decomposable X) U.base) (amber :
        LiftsMarkedIso phasedWordLabel p)
    (ym : (i : _) → ((underlyingDiagram Y).obj (phasedWordLabel i)).Obj)
    (d : DerivedHom U (MarkedDiagram.mk _ ym))
    {g : DerivedHom (restrictToAtlas s.withDisk X) (restrictToAtlas s.withDisk Y)}
    (j : (restrictToAtlasIncludeDisk s k X).Commutes (restrictToAtlasIncludeDisk s k Y)
      (p ≫ Holonomy.forgetLabels d ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable Y)) g) :
    Nonempty (MarkedRestriction (V := MarkedDiagram.mk (r := mark k) (restrictToAtlas s.withDisk Y)
          ym)
      ((restrictToAtlasIncludeDisk s k X).arrow ≫ p) d g) := by
  refine markedRestriction wx wy (LiftsMarkedIso.comp (liftsMarkedIso_restrictToAtlasIncludeDisk s k
        X) amber) ?_
  rw [RestrictionIso.Commutes, restrictToAtlasIncludeDisk_shaft (X := Y)] at j
  change _ ≫ ho (𝟙 _) = _ ≫ _ ≫ _ ≫ ho (𝟙 _) at j
  rw [ho_id, comp_id, comp_id] at j
  rw [assoc]
  exact j

open AtlasComparison

variable {S : PhasePair} (R : S.Reflection) (c : WordRealization .lifted models.annulus)
  {Y : SplitDiagram SurfaceContexts DGCat} (inc : Y ⟶ cylinderDiagram S .lifted)
  (l : AtlasComparison SurfaceContexts.jetPaths Y) (key : ReflectionSign)
  (follow : ∀ s : annulusAtlas.Decomposable, ReflectionEquivariant
      (jetReflection annularReflections.withDisk s.withDisk key)
    (restrictedAction annularReflections.withDisk s.withDisk Y) (l.map s))

def compareAtMeridian (k : annulusAtlas.Key) (t : torus.Decomposable)
    {P : CategoryTheory.BigradedDG.Morita.IndexedCategory balancedWord}
    (goal : CategoryTheory.BigradedDG.Morita.QuasiFunctor P (diskWords R c) id)
    (wx : ExtendedFromDisk annulusAtlas (jetPaths (extendedAtlas t)).activeCat)
      (wy : ExtendedFromDisk annulusAtlas (restrictToAtlas (extendedAtlas t) Y).activeCat)
    (ore_ok : InvariantUnderEquivalence jetGroupSplitting)
    {xm : (i : _) → ((jetSlots diskAtlas).obj (phasedWordLabel i)).Obj}
    {ym : (i : _) → ((underlyingDiagram Y).obj (phasedWordLabel i)).Obj}
    (d : DerivedHom (MarkedDiagram.mk _ xm) (MarkedDiagram.mk _ ym))
    (w : DerivedHom (jetSlots diskAtlas) (underlyingDiagram Y))
    (via : Holonomy.forgetLabels d = w)
    {badge : (markedWords (MarkedDiagram.mk _ ym)).indexed ⟶ (diskWords R c).indexed}
    (bd : badge.obj = id)
    (cin : ComparisonLift d badge goal.markedMap)
    (align : wordEvaluation.inclusion (wordLabel diskMarking.one) (MarkedDiagram.mk _ ym) ≫
        restrictedInclusion inc disk_decomposable =
      badge ≫ inWire R c)
    (j : (restrictToAtlasIncludeDisk (singletonAtlas_decomposable t) k SurfaceContexts.jetPaths).Commutes
      (restrictToAtlasIncludeDisk (singletonAtlas_decomposable t) k Y)
      ((jetCospan diskAtlas_decomposable).send ≫ w ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable
            Y))
      (l.map (singletonAtlas_decomposable t))) :
    ClassicalComparison goal (enterAnnulus R c)
      ((JetRealization.ofComparison inc l key follow).mapEnd t) := by
  let r := (ring_out (singletonAtlas_decomposable t) k wy wx (jetCospan diskAtlas_decomposable).send
    (ComparisonCospan.liftsMarkedIso _ _ (jetCospan_we ore_ok)) ym d (by rw [via]; exact j)).some
  have := r.iso
  exact ClassicalComparison.transportAlongLabels inc R c k t goal r.x ym r.e badge bd
    (cin.pre r.i r.square) align _
    (by rw [r.eq]; rfl)

end Holonomy

end

end OAI.Geometry.ExoticSphere
