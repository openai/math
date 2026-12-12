import OAI.CategoryTheory.DG.MoritaInvariance
import OAI.Geometry.Skein.Collar.DualityTransport
import OAI.Geometry.Skein.Collar.PathComparison
import OAI.Geometry.Skein.CupDescent
import OAI.Geometry.Skein.CupPairing
import OAI.Geometry.Skein.DiskDescent
import OAI.Geometry.Skein.PairingDescent

/-!
Local evaluations of compatible pairs transport along surface equivalences to arbitrary boundary
data.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG
open _root_.CategoryTheory

variable {A B : DG.DGCat}

lemma GrassmannH.via_heq {a b c d : A.Obj} {f : GrassmannHomH A a b} {g : GrassmannHomH A c d}
    (l : a = c) (r : b = d) (e : HEq f g) (F : A ⟶ B) :
    HEq (GrassmannH.via F f) (GrassmannH.via F g) := by cases l; cases r; cases e; rfl

lemma GrassmannH.heq_via {a b : A.Obj} (F : A ⟶ B)
    {c d : B.Obj} (l : F.obj a = c) (r : F.obj b = d) (f : GrassmannHomH A a b) :
    HEq (GrassmannH.arrow (DGCat.on F l r) f) (GrassmannH.via F f) := by cases l; cases r; rfl

lemma PointedTarget.Map.send_heq {x y : PointedTarget} (f : Map x y) {a b} (e : f.src.obj a = b)
    (u : x.PointedHom a) :
    HEq (f.send e u) (GrassmannH.via f.tgt u) :=
  GrassmannH.heq_via ..

lemma BarGluing.BundledDGHom.heq_plain {a : BarGluing.BundledDGHom A} {b : BarGluing.BundledDGHom B}
    {f : A ⟶ B}
    (h : a.map f = b) :
    HEq (GrassmannH.via f (GrassmannH.pure a.val)) (GrassmannH.pure b.val) := by
  cases h
  exact heq_of_eq (GrassmannH.map_pure ..)

end CategoryTheory.DG

namespace Geometry.Skein.PairingDescent
open OAI.CategoryTheory.DG EnhancedSewing Collar SeamAction CylinderReparam Skein BallGerm
  CylinderMovie
open OAI.CategoryTheory.DG.PathColor hiding Diagram

variable {h : PhaseMode} {Y Z : Manifold.Collars.OrientedManifold 2}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Collar.Reflection E)
    {K : BallOperations} [HasMovieOperations] [IntervalOperations]

structure CompatiblePair (T : MovieEvaluation K E) (s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h Y)) where
  x : MarkedObject E (intervalColor s.tgt s.src)
  y : MarkedObject E (intervalColor s.src s.tgt)
  switch : y.closedExpression = cylinderReverse _ _ x.closedExpression
  compatibility : T.DualityData x y

namespace CompatiblePair

variable {T : MovieEvaluation K E} {s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h Y)}
    (v : CompatiblePair T s) (f : SurfaceMap h Y Z) (tunes : T.HasDuals)

def mapPair : CompatiblePair T (s.relabel f.j) where
  x := v.x.send (cylinderRoute (f.via s.tgt) (f.via s.src))
  y := v.y.send (cylinderRoute (f.via s.src) (f.via s.tgt))
  switch := show (cylinderRoute _ _).sendClosedExpression v.y.closedExpression = _ from
    (congrArg _ v.switch).trans (cylinderReverse_route ..)
  compatibility := (tunes _ _ (MarkedObject.bar_intervalColorPhaseChange _ _ ((congrArg _ v.switch).trans (cylinderReverse_route ..)))).some

abbrev slot := v.x.both v.y

abbrev adjointValue := adjointPair s v.x v.y v.compatibility.adj

abbrev pairing := dualPair t s v.x v.y v.switch

lemma send_slot :
    (((f.via.move E).compositionMap s).src).obj v.slot =
      (v.mapPair f tunes).slot :=
  MarkedObject.both_send ..

lemma send_adjointValue :
    ((f.via.move E).compositionMap s).send (v.send_slot f tunes) v.adjointValue =
    (v.mapPair f tunes).adjointValue := by
  refine eq_of_heq ((PointedTarget.Map.send_heq ..).trans ?_)
  refine (GrassmannH.via_heq (seed_pin s E) (inducedPair_eq_composite s v.x v.y)
    (heq_adjointPair s v.x v.y v.compatibility.adj) _).trans ?_
  exact (BarGluing.BundledDGHom.heq_plain (MovieEvaluation.dualityData_route (f.via s.tgt)
        (f.via s.src)
    v.compatibility (v.mapPair f tunes).compatibility rfl rfl)).trans (heq_adjointPair ..).symm

lemma send_pairing :
    HEq (GrassmannH.via ((f.via.move E).positive.app s.vertexString) (v.pairing t))
      ((v.mapPair f tunes).pairing t) := by
  have e := comparisonDiagram_both t s v.x v.y v.switch
  let F := (cylinderRoute (f.via s.src) (f.via s.tgt)).liftToClasses E
  have h :=
    GrassmannH.via_heq (A := E.obj ctx⟦intervalColor s.src s.tgt⟧) (congrArg Prod.snd e)
      (congrArg Prod.fst e)
    (heq_dualPair t s v.x v.y v.switch) F
  have h' := GrassmannH.via_ident F v.y.label
  have h'' :=
    heq_dualPair t _ (v.mapPair f tunes).x (v.mapPair f tunes).y (v.mapPair f tunes).switch
  exact (h.trans (heq_of_eq h')).trans h''.symm

end CompatiblePair
end Geometry.Skein.PairingDescent

end

end OAI

/-! ## Return to all surfaces -/

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing Collar SeamAction CylinderReparam Skein BallGerm
  CylinderMovie
open CupDescent

variable {h : PhaseMode} {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2)
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Collar.Reflection E)

/-- Restricted atlas. -/
def localDiagram (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    PathDiagramFamily (labelQuiver h Y) where
  obj i := (surfaceDiagram E).obj (Y i)
  map g := (surfaceDiagram E).map (inducedMap h g)

def restrictedComparison : PairingDiagram (localDiagram Y E) (localDiagram Y E) where
  neg i := (comparison t).neg (Y i)
  pos i := (comparison t).pos (Y i)
  natural g := (comparison t).natural (inducedMap h g)

/-- Family with a representative for everything. -/
structure RepresentativeFamily where
  representative : Manifold.Collars.OrientedManifold 2 → I
  equiv (u) : SurfaceEquiv u (Y (representative u))

def of_code_surjective (w : ∀ u, ∃ i, Manifold.Collars.ManifoldCodes.manifoldCode u =
      Manifold.Collars.ManifoldCodes.manifoldCode (Y i)) :
    RepresentativeFamily Y where
  representative u := (w u).choose
  equiv u := .ofCodeEq (w u).choose_spec

namespace RepresentativeFamily

variable {Y} (s : RepresentativeFamily Y)

def surfaceMap (h : PhaseMode) (u : Manifold.Collars.OrientedManifold 2) :=
  inducedMap h (s.equiv u).send

def indexDiagram (h : PhaseMode) : (surfaceIndex h).Map (labelQuiver h Y) where
  index := s.representative
  edge {u v} f := (s.equiv u).back.comp (f.k.comp (s.equiv v).send)
  colors u := (s.surfaceMap h u).j

def diagramMap (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    (surfaceDiagram E).Map (s.indexDiagram h) (localDiagram Y E) where
  app u := (surfaceDiagram E).map (s.surfaceMap h u)
  natural {u v} f := SurfaceMap.move_square E f (s.surfaceMap h v) (s.surfaceMap h u)
    (inducedMap h _) <| funext fun x =>
      congrArg ((s.equiv v).send.f ∘ f.k.f) ((s.equiv u).left x).symm

lemma square :
    (comparison t).Square (restrictedComparison Y t) (s.diagramMap E) (s.diagramMap E) where
  compatibility u := (comparison t).natural (s.surfaceMap h u)

lemma weak : (s.diagramMap E).Weak := by
  intro u x
  have : CategoryTheory.IsIso (((s.diagramMap E).app u).app x) := (s.equiv u).iso E x
  exact WeakEq.iso _

lemma preservesGrading (h : PhaseMode) :
    DegreeFunction.Same (s.indexDiagram h) (grading h) (boundaryDegree h Y) :=
  fun u => (grading h).eq (s.surfaceMap h u)

end RepresentativeFamily

abbrev RestrictedPathway (K : PathRepFunctor) :=
  (restrictedComparison Y t).RepComparison K (boundaryDegree h Y)

variable {K : PathRepFunctor} {B : BallOperations} [HasMovieOperations] [IntervalOperations]

def EvaluatesLocalPairs (p : RestrictedPathway Y t K) (T : MovieEvaluation B E) : Prop :=
  ∀ i s (v : CompatiblePair T s), (restrictedComparison Y t).Represents p i s v.slot v.adjointValue
    (v.pairing t)

theorem exists_descendedAction_evaluatesAllPairs (s : RepresentativeFamily Y) (k : E.SegalCof)
    (p : RestrictedPathway Y t K) (T : MovieEvaluation B E) (ht : T.HasDuals)
      (hp : EvaluatesLocalPairs Y t p T) :
    ∃ q : (comparisonDiagram t).DescendedAction K, EvaluatesAllPairs t q T := by
  obtain ⟨q, e⟩ := (s.square t).pull (s.preservesGrading h)
    (fun _ => actionDiagram_ready k) (fun _ => actionDiagram_ready k)
    s.weak s.weak p
  refine ⟨q, ?_⟩
  intro u a x y w c
  let v : CompatiblePair T a := ⟨x, y, w, c⟩
  change (comparison t).Represents q u a v.slot v.adjointValue (v.pairing t)
  exact (e.iff s.weak (i := u) (s := a) (a := v.slot) (b := (v.mapPair (s.surfaceMap h u) ht).slot)
    (v.send_slot _ _) (v.send_adjointValue _ _) (v.send_pairing t _ _)).mpr (hp _ _ (v.mapPair _ _))

end

end OAI.Geometry.Skein.PairingDescent

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.Collar
  OAI.Geometry.Skein.SeamAction

open OAI.Geometry.Skein OAI.Geometry.Skein.BallGerm OAI.Geometry.Skein.CylinderMovie
  OAI.Geometry.Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.DGCat
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace Geometry.Skein.Collar.ComparisonSpan

variable {h : PhaseMode} {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}
  (S : ComparisonSpan F E) {a : BoundaryColor h}

lemma duplex (x y : MarkedObject E a) (m : (phasedFiber F a.site).cohomHom x.wire y.wire) :
    ∃ z : BarGluing.DGHom (S.closedFiber a).toCategory x.closedExpression y.closedExpression,
      (BundledDGHom.put z).map (S.toGeometric a) = BundledDGHom.put
        (A := (phasedFiber F a.site).toCategory) (x := x.wire) (y := y.wire) m ∧
      (BundledDGHom.put z).map (S.toClasses a) =
        BundledDGHom.put (A := E.obj ctx⟦a⟧) (x := x.label) (y := y.label)
          (S.transferHomology x y m) := by
  rcases x with ⟨x, _, rfl, _, rfl⟩
  rcases y with ⟨y, _, rfl, _, rfl⟩
  obtain ⟨z, rfl⟩ := ((quasi_iff_total _).mp ((S.dk_toGeometric a).1 x y)).2 m
  exact ⟨z, rfl, congrArg BundledDGHom.put (S.transferHomology_pin_closedExpression x y z).symm⟩

end Geometry.Skein.Collar.ComparisonSpan

namespace Geometry.Skein.SpatialAlgebra.Calibration

variable {K : BallOperations} [HasMovieOperations] {S : PhasePair} {R : S.Reflection}
    {k : CylinderModels K} (n : Calibration k R)
    {r : FilmEvaluation K R.diskAction} (p : GradedEvaluation r)

def PreservesEvaluation :=
  ∀ {h} {z : PhasedSite h} {x y : EnhancedSewing.PhasedTangle z} (m : WireMovie K x y),
    p.evaluate m = (n.forward h).map trivial ((k.skeinPresentation h).movieClass m)

open OAI.CategoryTheory.BigradedDG.MarkedRepresentation

lemma evaluation_congr (pm : n.PreservesEvaluation p)
    {h : PhaseMode} {z : PhasedSite h} {b : Background h z.piece} (e : site z = b)
    {x y : EnhancedSewing.PhasedTangle z} (u : WireMovie K x y) {x' y' : DecoratedTangle b}
      (v : Movie K x' y') (d : u.val = v.val) :
    (BundledDGHom.put (A := (phasedFiber (S.globalDiagram h) z).toCategory) (x := x) (y := y)
        (p.evaluate u)).map
        (enterPhasedFiber (S.globalDiagram h) z ≫ reindex _ e) =
      BundledDGHom.put (A := (actual (S.globalDiagram h) b).toCategory) (x := x') (y := y')
        ((n.cylinderCalibration h).realize v) := by
  subst b
  obtain ⟨rfl, rfl⟩ :=
    (Movie.endCondition u).unique (Movie.endCondition v) (congrArg GermDiagram.field d)
  cases show u = v from Subtype.ext d
  change BundledDGHom.put (A := (actual (S.globalDiagram h) (site z)).toCategory)
    (x := decoratedTangle x) (y := decoratedTangle y)
    (mapH ((actual (S.globalDiagram h) (site z)).homComplex (decoratedTangle x) (decoratedTangle y)).id (p.evaluate u)) = _
  erw [mapH_id]
  exact congrArg (BundledDGHom.put (A := (actual (S.globalDiagram h) (site z)).toCategory)
      (x := decoratedTangle x) (y := decoratedTangle y)) (pm u)

end Geometry.Skein.SpatialAlgebra.Calibration

namespace CategoryTheory.DG

variable {A : DG.DGCat} {x y a b : A.Obj}

private lemma exists_reindexedClass (t : BundledDGHom A) (l : t.src = a) (r : t.dst = b) :
    ∃ w : GrassmannHomH A a b,
      ∀ {B : DG.DGCat} {g : A ⟶ B} {v : BundledDGHom B},
        t.map g = v → HEq (GrassmannH.via g w) (GrassmannH.pure v.val) := by
  cases l; cases r; exact ⟨GrassmannH.pure t.val, fun h => BundledDGHom.heq_plain h⟩

private lemma mapClass_of_triangle {B C : DG.DGCat} {f : A ⟶ B} {p : B ⟶ C} {r : A ⟶ C}
    (e : f ≫ p = r) {z : BundledDGHom A} {u : BundledDGHom C} (h : z.map r = u) :
    (z.map f).map p = u := by rw [← BundledDGHom.map_comp,e,h]

structure MapsToClass {A B : DG.DGCat} {x y : A.Obj} {z w : B.Obj}
    (f : A ⟶ B) (m : GrassmannHomH A x y) (u : BarGluing.DGHom B z w) : Prop where
  heq : HEq (GrassmannH.via f m) (GrassmannH.pure u)

lemma MapsToClass.step {X Y : PointedTarget} (f : X.Map Y) {d d'} (e : f.src.obj d = d')
    (m : X.PointedHom d) {g : Y.tgt ⟶ A} {v : BarGluing.DGHom A x y}
    (r : MapsToClass (f.tgt ≫ g) m v) :
    MapsToClass g (f.send e m) v :=
  ⟨(f.via_send e m g).symm.trans r.heq⟩

lemma PointedTarget.transportClasses {B C : DG.DGCat} (X : PointedTarget) (a : X.src.Obj)
    (f : A ⟶ X.tgt) {p : X.tgt ⟶ B} {q : X.tgt ⟶ C}
    {r : A ⟶ B} {s : A ⟶ C}
    {x₁ y₁ : B.Obj} {x₂ y₂ : C.Obj}
    (u : BarGluing.DGHom B x₁ y₁) (v : BarGluing.DGHom C x₂ y₂)
    (l : f.obj x = X.basepoint) (d : f.obj y = X.arrow.obj a)
    (e : f ≫ p = r) (e' : f ≫ q = s)
    (z : BarGluing.DGHom A x y)
    (h : (BundledDGHom.put z).map r = BundledDGHom.put u)
    (k : (BundledDGHom.put z).map s = BundledDGHom.put v) :
    ∃ m : X.PointedHom a,
      MapsToClass p m u ∧ MapsToClass q m v := by
  obtain ⟨m, t⟩ := exists_reindexedClass ((BundledDGHom.put z).map f) l d
  exact ⟨m,
    (show MapsToClass p m (BundledDGHom.put u).val from ⟨t (mapClass_of_triangle e h)⟩),
    (show MapsToClass q m (BundledDGHom.put v).val from ⟨t (mapClass_of_triangle e' k)⟩)⟩

end CategoryTheory.DG

namespace Geometry.Skein.MirrorComparison.DualityData

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}
    {F : GlobalDiagram h} {r : Mirror F} [CylinderReparam.IntervalOperations]
    {a : MirrorComparison.Color h Y P} (p : DualityData a)

lemma representsCup_from (c : CupCap.CupSystem r)
    {d : (p.representableTest (framedDiagram Y F)).src.Obj}
    {x : DecoratedTangle (a.x.get P.point).rev.signature}
    (e : p.actualBack (𝟙 _) d P.point = x)
    {m : (p.representableTest (framedDiagram Y F)).PointedHom d}
    (g : MapsToClass (evaluatePair a (𝟙 _) P.point) m (c.cup x .half)) :
    p.RepresentsCup (𝟙 _) d c m := by
  subst x
  exact g.heq

end Geometry.Skein.MirrorComparison.DualityData

namespace Geometry.Skein.Collar.EquivariantModel
open CupDescent CupDescent.RealizationFunctors CupDescent.PointedCospan ComparisonSpan
  SpatialAlgebra

variable {I : Type} {S : PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) {h : PhaseMode} (Y : I → Manifold.Collars.OrientedManifold 2)
    (i : I) (s : PathColor.SingleEdge (SurfacePoints h (Y i)))

open PairingDescent MirrorComparison MirrorComparison.ReversalTest CylinderReparam

variable {K : BallOperations} [HasMovieOperations]
    {k : CylinderModels K} {r : FilmEvaluation K R.diskAction} {p : GradedEvaluation r}
      {ρ : EvaluatesPaths p}

theorem exists_common_cup (n : Calibration k R) (pm : n.PreservesEvaluation p)
    [IntervalOperations] (v : CompatiblePair (M.movieEvaluation ρ h) s) :
    ∃ m : (M.localizedFiber Y i s).PointedHom (M.chosenPoint Y i s v.x v.y),
      HEq (GrassmannH.via ((M.toClassLabels h Y).app (cospan Y i s).tgt) m) v.adjointValue ∧
      (dualityData Y i s).RepresentsCup (𝟙 _) (M.spatialMark Y i s v.x v.y) (n.cupPairing h)
        (((cospan Y i s).map (M.toSpatialDiagram h Y)).send rfl m) := by
  obtain ⟨f, pic, fee⟩ := v.compatibility.cupExpression .half
  obtain ⟨z, a, b⟩ := (M.comparisonSpan h).duplex _ _ (p.evaluate f)
  have bill :=
    n.evaluation_congr p pm (label_signature s.tgt s.tgt).symm f
      (CupCap.cupMovie K v.x.configuration .half) pic
  have cup := (BundledDGHom.map_comp (BundledDGHom.put z) _ _).trans
    ((congrArg (fun w => BundledDGHom.map w (MarkedRepresentation.enter R s.tgt s.tgt)) a).trans bill)
  obtain ⟨m, left, right⟩ := (M.localizedFiber Y i s).transportClasses _ _ _ _
    (M.comparisonMap_seed Y i s) (M.comparisonMap_join Y i s v.x v.y)
    (M.comparisonMap_classLabels Y i s) (M.comparisonMap_evaluatePair Y i s Topology.Prism.unit.point) z (b.trans fee) cup
  refine ⟨m, left.heq.trans (heq_adjointPair s v.x v.y v.compatibility.adj).symm, ?_⟩
  exact (dualityData Y i s).representsCup_from (n.cupPairing h)
    (M.spatialMark_endpoints Y i s v.x v.y Topology.Prism.unit.point).1
    (MapsToClass.step ((cospan Y i s).map (M.toSpatialDiagram h Y)) rfl m right)

end Geometry.Skein.Collar.EquivariantModel

end

end OAI

/-! ## Entering the atlas -/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  Collar SeamAction

namespace CupDescent.PairingDiagram.Square

variable {D : ColorQuiver} {X T Y U : PathDiagramFamily D} {B : PairingDiagram X T}
  {B' : PairingDiagram Y U}
    {f : X.Map D.refl Y} {g : T.Map D.refl U}

theorem stop (e : Square B B' f g)
    (i : D.Index) (s : PathColor.SingleEdge (D.Colors i))
    (a : X.Source i s) :
    ((g.positiveAlgebra.app i).app s.vertexString).obj (B.stop i s a) =
      B'.stop i s (((f.app i).compositionMap s).src.obj a) := by
    have w :=
      congrArg (fun t => AlgebraDiagram.Map.app t s.vertexString)
        (e.compatibility i).diagonalComparison_natural
    exact congrArg Prod.fst (DGCat.obj_congr w a)

end CupDescent.PairingDiagram.Square

namespace Collar.EquivariantModel
open OAI.CategoryTheory.DG.DGCat CupDescent CupDescent.RealizationFunctors CupDescent.CupData
open PairingDescent

universe u
variable {I : Type} {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

private lemma goes {J : Type*} [Category* J] [HasProjections J] (X : SplitDiagram J DGCat)
    {x y : J} {f g : x ⟶ y} {hf : Active f} {hg : Active g}
    (e : f = g) :
    X.map hf = X.map hg := by cases e; rfl

def compareLabels :
    (pathFamily (M.classLabels h Y)).Map (labelQuiver h Y).refl
      (localDiagram Y (M.classDiagram h)) where
  app i := PathColor.DiagramMap.vertical (SplitDiagram.castHom
    (PreservesCuts.pullObj_eq_of ((pathEmbeddingS h Y i).comp (normalizedRealization_tight h Y).toPreservesCuts)
      (markingDiagram_tight id).toPreservesCuts (normalizedRealization_eq h Y i) (M.classDiagram h)))
  natural f :=
    .of_eq (PathColor.DiagramMap.ext (funext fun x => goes (M.classDiagram h) (normalizedRealization_transport h Y f x)))

lemma comparison_we : (M.compareLabels h Y).Weak :=
  fun _ _ => WeakEq.id _

private lemma delayed {X Y Z : DGCat} {u v : X ⟶ Y} (h : u = v)
    (t : opp.obj Y ⟶ Z) :
    (𝟙 _ ≫ (opp.map u ≫ t)) ≫ 𝟙 _ =
      opp.map (𝟙 X) ≫ (opp.map v ≫ t) := by cases h; rfl

lemma reflection_square :
    (pairingDiagramId (M.reflectClassLabels h Y).hom).Square
      (restrictedComparison Y (M.reflectionE h)) (M.compareLabels h Y) (M.compareLabels h Y) where
  compatibility i := ⟨fun _ => rfl, fun x => by
    have e := normalizedRealization_reflection h Y i x
    have k := goes (M.classDiagram h)
      (hf := Active.iso ((normalizedRealizationR h Y).hom.app ((pathEmbedding h Y i).obj x)))
      (hg := reverseMap_active id x) e
    have v := delayed k ((M.reflectionE h).hom.app ((markingDiagram id).obj x))
    exact v⟩

def compareDegree (T : CupData h Y) (m : T.M) :=
  (T.pathTarget (M.classLabels h Y) m).comp (((M.compareLabels h Y).app (T.i m)).compositionMap
      (T.s m))

variable {h Y} {T : CupData.{u} h Y} {a : T.UnspacedObjects (M.classLabels h Y)}
    {K : PathRepFunctor}

private lemma ident_heq {X : DGCat} {x y : X.Obj} (e : x = y) :
    HEq (GrassmannH.ident X x) (GrassmannH.ident X y) := by cases e; rfl

theorem exists_pairing_of_compatible (Q : AlgebraRep.Resolution)
    (P : PointedHoms a) (c : ComparisonCriterion K (M.reflectClassLabels h Y).hom P) :
    ∃ p : RestrictedPathway Y (M.reflectionE h) K,
      let v := restrictedComparison Y (M.reflectionE h)
      ∀ (m : T.M) (g : v.ComparisonHom (T.i m) (T.s m) (a m)),
        HEq g (GrassmannH.ident _ (v.stop (T.i m) (T.s m) (a m))) →
          v.Represents p (T.i m) (T.s m) (a m)
            ((M.compareDegree h Y T m).send rfl (P m)) g := by
  obtain ⟨p, u⟩ := c
  have r : (localDiagram Y (M.classDiagram h)).SegalCof :=
    fun _ => actionDiagram_ready (M.segalCof_classes h)
  obtain ⟨q, d⟩ := (M.reflection_square h Y).push Q (M.smoothlyRealizable_classLabels h Y) r
    (M.comparison_we h Y) (M.comparison_we h Y) p
  refine ⟨q, fun m g hg => ?_⟩
  obtain ⟨b, f, k⟩ := u m
  have j := ident_heq ((M.reflection_square h Y).stop (T.i m) (T.s m) (a m))
  have w := (heq_of_eq (GrassmannH.via_id b)).trans (k.trans (j.trans hg.symm))
  exact (d.iff (M.comparison_we h Y) rfl
    (PointedTarget.Map.send_comp (T.pathTarget (M.classLabels h Y) m)
      (((M.compareLabels h Y).app (T.i m)).compositionMap (T.s m)) rfl rfl (P m)) w).mp f

end Collar.EquivariantModel

end

end OAI.Geometry.Skein

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.Collar
  OAI.Geometry.Skein.SeamAction

namespace CategoryTheory.DG.PointedTarget.Map

private lemma via_clear {A B : DG.DGCat} {x y : A.Obj} (e : A = B)
    (w : GrassmannHomH A x y) :
    HEq (GrassmannH.via (𝟙 _ ≫ eqToHom e) w) w := by
  cases e
  simp only [eqToHom_refl]
  exact heq_of_eq (GrassmannH.via_id w)

lemma send_of_comp {X Y Z : PointedTarget}
    (f : X.Map Y) (g : Y.Map Z) {a b c}
    (e : f.src.obj a = b) (d : g.src.obj b = c) (n : X.PointedHom a) (v : Z.PointedHom c)
    (p : Y.tgt = Z.tgt) (k : g.tgt = 𝟙 _ ≫ eqToHom p)
    (h : HEq (GrassmannH.via f.tgt n) v) :
    g.send d (f.send e n) = v := by
  refine eq_of_heq ((g.send_heq ..).trans ?_)
  rw [k]
  exact (via_clear ..).trans ((f.send_heq ..).trans h)

end CategoryTheory.DG.PointedTarget.Map

namespace Geometry.Skein.PairingDescent
open OAI.CategoryTheory.DG.DGCat CupDescent CylinderReparam Skein BallGerm CylinderMovie

variable {h : PhaseMode} {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2)
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Collar.Reflection E)
    {K : BallOperations} [HasMovieOperations] [IntervalOperations]

omit [HasMovieOperations] [IntervalOperations] in
private lemma ident_heq_of_obj_eq {X : DGCat} {a b : X.Obj} (e : a = b) :
    HEq (GrassmannH.ident X a) (GrassmannH.ident X b) := by cases e; rfl

lemma CompatiblePair.stop_pairing {T : MovieEvaluation K E}
    (i : I) (s : PathColor.SingleEdge (SurfacePoints h (Y i))) (v : CompatiblePair T s) :
    HEq (v.pairing t) (GrassmannH.ident _ ((restrictedComparison Y t).stop i s v.slot)) := by
  refine (heq_dualPair ..).trans ?_
  exact ident_heq_of_obj_eq (congrArg Prod.fst (comparisonDiagram_both t s v.x v.y v.switch)).symm

structure IndexedPair (T : MovieEvaluation K E) where
  i : I
  s : PathColor.SingleEdge (SurfacePoints h (Y i))
  compatiblePair : CompatiblePair T s

def pairingFamily (T : MovieEvaluation K E) : CupData.{0} h Y where
  M := IndexedPair Y T
  i := IndexedPair.i
  s := IndexedPair.s

end Geometry.Skein.PairingDescent

namespace Geometry.Skein.Collar.EquivariantModel
open CupDescent CupDescent.CupData PairingDescent
open Skein BallGerm CylinderMovie CylinderReparam SpatialAlgebra MirrorComparison

attribute [local instance] DGCat.relativeDK

variable {I : Type} {S : PhasePair} {R : S.Reflection} (M : EquivariantModel R)
    {K : BallOperations} [HasMovieOperations] {k : CylinderModels K}
    {r : FilmEvaluation K R.diskAction} {p : GradedEvaluation r}
    (ρ : EvaluatesPaths p) (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)
      [IntervalOperations]

local notation "T" => pairingFamily Y (M.movieEvaluation ρ h)

def familyMarks : (T).SpacedObjects (M.familyLabels h Y) :=
  fun m => M.chosenPoint Y m.i m.s m.compatiblePair.x m.compatiblePair.y

def spatialMarks : (T).SpacedObjects (realizationDiagram Y (S.globalDiagram h)) :=
  fun m => M.spatialMark Y m.i m.s m.compatiblePair.x m.compatiblePair.y

def classMarks : (T).UnspacedObjects (M.classLabels h Y) :=
  fun m => m.compatiblePair.slot

lemma marks_toClasses :
    MarkedEquivalence (M.familyMarks ρ h Y) (M.classMarks ρ h Y) (M.toClassLabels h Y) where
  we := M.we_toClassLabels h Y
  hit m := M.chosenPoint_classLabels Y m.i m.s ..

lemma marks_toSpatial :
    MarkedEquivalence (M.familyMarks ρ h Y) (M.spatialMarks ρ h Y) (M.toSpatialDiagram h Y) where
  we := M.we_toSpatialDiagram h Y
  hit _ := rfl

lemma marks_reflected :
    ReflectionEquivalence (M.familyMarks ρ h Y) (M.reflectFamilyLabels h Y).hom where
  we := WeakEq.iso _
  hit m := M.chosenPoint_activePlacement Y m.i m.s m.compatiblePair.x m.compatiblePair.y m.compatiblePair.switch

lemma exists_pairing_lift (n : Calibration k R) (pm : n.PreservesEvaluation p) :
    ∃ P : PointedHoms (M.familyMarks ρ h Y),
      (∀ m : (T).M, (M.compareDegree h Y T m).send rfl
        ((M.marks_toClasses ρ h Y).forward P m) = m.compatiblePair.adjointValue) ∧
      RealizesActualCups (n.cupPairing h) ((M.marks_toSpatial ρ h Y).forward P) := by
  choose P e w using fun m : (T).M => M.exists_common_cup Y m.i m.s n pm m.compatiblePair
  refine ⟨P, fun m => ?_, ?_, w⟩
  · exact PointedTarget.Map.send_of_comp (((T).cospan m).map _) _ _ _ _ _ rfl rfl (e m)
  · exact fun m => M.spatialMark_kindled Y m.i m.s _ _ m.compatiblePair.compatibility.bar

theorem exists_localPairing (Q : AlgebraRep.Resolution)
    {L : PathRepFunctor} (o : ProducesComparisons L) (u : IsLocal (S.globalDiagram h))
    (l : DiskDescent.SingletonAgreement.{0} (framedDiagram Y (S.globalDiagram h)))
    (n : Calibration k R) (pm : n.PreservesEvaluation p) :
    ∃ q : RestrictedPathway Y (M.reflectionE h) L, EvaluatesLocalPairs Y (M.reflectionE h) q
      (M.movieEvaluation ρ h) := by
  obtain ⟨P, e, w⟩ := M.exists_pairing_lift ρ h Y n pm
  obtain ⟨q, r⟩ := M.exists_pairing_of_compatible Q _ (M.pairing_compatible Q o u l
    (M.marks_toClasses ..) (M.marks_toSpatial ..) (M.marks_reflected ..) P w)
  refine ⟨q, ?_⟩
  intro i s v
  have k := r ⟨i, s, v⟩ _ (v.stop_pairing Y (M.reflectionE h) i s)
  rw [e] at k
  exact k

end Geometry.Skein.Collar.EquivariantModel

end

end OAI

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder Collar SeamAction

namespace PairingDescent

abbrev SurfaceIndex :=
  ℕ ⊕ { c : Manifold.Collars.ManifoldCodes.ManifoldCode 2 // ∃ s,
      Manifold.Collars.ManifoldCodes.manifoldCode s = c }

def surfaces : SurfaceIndex → Manifold.Collars.OrientedManifold 2
  | .inl n => DiskDensity.Disks n
  | .inr c => c.2.choose

def representatives : RepresentativeFamily surfaces :=
  of_code_surjective surfaces fun s =>
    have h :
        ∃ y, Manifold.Collars.ManifoldCodes.manifoldCode y =
          Manifold.Collars.ManifoldCodes.manifoldCode s := ⟨s, rfl⟩
    ⟨.inr ⟨_, h⟩, h.choose_spec.symm⟩

lemma surfaces_disks : DiskDescent.ContainsDisks surfaces :=
  ⟨Sum.inl, rfl⟩

end PairingDescent

open PairingDescent Skein BallGerm CylinderMovie SpatialAlgebra

theorem Collar.EquivariantModel.exists_pairingEvaluation [HasMovieOperations]
    [CylinderReparam.IntervalOperations]
    {S : PhasePair} {R : S.Reflection} (M : EquivariantModel R)
      (P : MirrorComparison.ComparisonProvider)
    {K} {k : CylinderModels K} (n : Calibration k R) {s : FilmEvaluation K R.diskAction}
    (p : GradedEvaluation s) (ρ : EvaluatesPaths p)
    (match_price : ∀ {h} {z : PhasedSite h} {x y : EnhancedSewing.PhasedTangle z}
        (m : WireMovie K x y),
      p.evaluate m = (n.forward h).map trivial ((k.skeinPresentation h).movieClass m))
    (h : PhaseMode) (d : DiskDescent.SingletonDescent.{0} (S.globalDiagram h))
      (t : (M.movieEvaluation ρ h).HasDuals) :
    ∃ q : (comparisonDiagram (M.reflectionE h)).DescendedAction P.pairingDiagram,
      EvaluatesAllPairs (M.reflectionE h) q (M.movieEvaluation ρ h) := by
  obtain ⟨q, r⟩ :=
    M.exists_localPairing ρ h surfaces AlgebraRep.barResolution P.producesComparisons (S.isLocal h)
    (d surfaces surfaces_disks) n match_price
  exact exists_descendedAction_evaluatesAllPairs surfaces (M.reflectionE h) representatives (M.segalCof_classes h)
    q (M.movieEvaluation ρ h) t r

end

end OAI.Geometry.Skein
