import OAI.Geometry.Skein.Collar.CupsAndCaps
import OAI.Geometry.Skein.Collar.TransportOfMarks
import OAI.Geometry.Skein.CupCap.Naturality
import OAI.Geometry.Skein.MapsAcrossCuts

/-!
A change of cylinder placement transports marked duality data and its horizontal composites.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing SeamAction CylinderReparam PhasedTangle Cylinder
open _root_.CategoryTheory

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {k : Manifold.Collars.OrientedEmbedding Y Y'}
    {p q r : SurfacePoints h Y} {p' q' r' : SurfacePoints h Y'}

namespace MarkedObject

lemma identityObject_send (hp : PushesMarking k p p') :
    (identityObject E p).send (cylinderRoute hp hp) = identityObject E p' :=
  Vacuum.unique (Vacuum.send _ (Expression.vac_vacuum (ι := Fin 0) rfl))
    (Expression.vac_vacuum (ι := Fin 0) rfl)

lemma join_send (hp : PushesMarking k p p') (hq : PushesMarking k q q') (hr : PushesMarking k r r')
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
      (g : OrderedPair) :
    (x.join y g).send (cylinderRoute hp hr) =
      (x.send (cylinderRoute hp hq)).join (y.send (cylinderRoute hq hr)) g := by
  let m := BinaryExpression.includePair
    (v := fun i => UnaryEmbedding (ctx⟦intervalColor p q, intervalColor q r⟧.color i) (ctx⟦intervalColor p' q', intervalColor q' r'⟧.color i))
    (cylinderRoute hp hq) (cylinderRoute hq hr)
  have t : UnaryEmbedding.Match m (cylinderRoute hp hr)
      (stackPlacement p q r (forkStrips g)) (stackPlacement p' q' r' (forkStrips g)) := by
    refine ⟨rfl, ?_⟩
    intro i _ _ z
    change Fin 2 at i
    fin_cases i
    · rw [stackPlacement_l, stackPlacement_l]; rfl
    · rw [stackPlacement_r, stackPlacement_r]; rfl
  apply ext
  change (cylinderRoute hp hr).sendExpression ((stackUnaryExpression p q r _).act x.closedExpression
      y.closedExpression) =
    (stackUnaryExpression p' q' r' _).act _ _
  unfold BinaryExpression.act
  refine t.send_closedExpression _ _ ?_ _ _
  intro i
  fin_cases i <;> rfl

end MarkedObject

open Skein BallGerm CylinderMovie CupCap OAI.CategoryTheory.DG.BarGluing

namespace MovieEvaluation

variable {K : BallOperations} [HasMovieOperations] [IntervalOperations] {T : MovieEvaluation K E}

variable (hp : PushesMarking k p p') (hq : PushesMarking k q q')
    {x : MarkedObject E (intervalColor p q)} {y : MarkedObject E (intervalColor q p)}
    {x' : MarkedObject E (intervalColor p' q')} {y' : MarkedObject E (intervalColor q' p')}

private lemma top (C : T.DualityData x y) :
    (x.join y .half).configuration = cupTarget x.configuration .half := by
  rw [x.join_configuration, MarkedObject.configuration_bar C.bar]

lemma dualityData_route (C : T.DualityData x y) (C' : T.DualityData x' y')
    (ex : x.send (cylinderRoute hp hq) = x')
    (ey : y.send (cylinderRoute hq hp) = y') :
    (BundledDGHom.put C.adj.η).map ((cylinderRoute hp hp).liftToClasses E) =
      BundledDGHom.put C'.adj.η := by
  subst x'; subst y'
  obtain ⟨s, u, v⟩ := common_covers x.configuration (x.send (cylinderRoute hp hq)).configuration
  let F : Unary (label p p).signature (label p' p').signature :=
    (phasedUnary (cylinderRoute hp hp).unaryExpression.uno).retag (fun _ => (label_signature p p).symm) (label_signature p' p').symm
  have hf : (F.placements ()).f = Prod.map k.f id :=
    congrArg Manifold.Collars.OrientedEmbedding.f ((cylinderRoute hp hp).unaryExpression_uno_e)
  have l :
      applyUnary F (constantDecoration (boundaryOfBeads p)) = constantDecoration
        (boundaryOfBeads p') :=
    congrArg MarkedObject.configuration (MarkedObject.identityObject_send (E := E) hp)
  have r : applyUnary F (cupTarget x.configuration .half) =
      cupTarget (x.send (cylinderRoute hp hq)).configuration .half := by
    rw [← top C, ← top C']
    exact congrArg MarkedObject.configuration (MarkedObject.join_send hp hq hp x y .half)
  have m := (C.cup .half u).by_plant (cylinderRoute hp hp).unaryExpression
    (placeUnary_spec F (cupSmoothCutoff K x.configuration .half u)) rfl rfl (constantDecoration (boundaryOfBeads p)) rfl
  have h : (placeUnary F (cupSmoothCutoff K x.configuration .half u)).val =
      (cupSmoothCutoff K (x.send (cylinderRoute hp hq)).configuration .half v).val :=
    congrArg Subtype.val (horizontal_cup u v .half hf l r)
  rw [h, ← MarkedObject.send_unaryExpression, ← MarkedObject.send_unaryExpression,
      MarkedObject.identityObject_send,
    MarkedObject.join_send hp hq hp, ← UnaryEmbedding.liftToClasses_unaryExpression] at m
  exact m.unique (C'.cup .half v)

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar
