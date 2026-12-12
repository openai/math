import OAI.Geometry.Skein.Collar.NormalizedReflection
import OAI.Geometry.Skein.Collar.ReflectionAndErasure
import OAI.Geometry.Skein.Collar.TransportOfMarks
import OAI.Geometry.Skein.OrientedPages

/-!
Reflection respects both comparison maps out of the geometric collar diagram.
-/

/-! ## Reflection -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.SeamAction
  OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory hiding Arrow
open Category OAI.CategoryTheory.DG.DGCat

variable {h : PhaseMode} {F : GlobalDiagram h}
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {S : ComparisonSpan F E}
  {R : Mirror F} {γ : Reflection E}

namespace Geometry.Skein.Collar

structure SpanReflection (S : ComparisonSpan F E) (R : Mirror F) (γ : Reflection E) where
  reflectFiber (b : BoundaryColor h) : (S.closedFiber b).toCategory ⟶ opp.obj (S.closedFiber b.minus).toCategory
  closedExpression {b} (x : ClosedExpression b) : (reflectFiber b).obj x = x.switched .minus
  raw (b) :
    reflectFiber b ≫ opp.map (S.toGeometric b.minus) = S.toGeometric b ≫ R.rev b.site
  toClasses (b) :
    reflectFiber b ≫ opp.map (S.toClasses b.minus) = S.toClasses b ≫ γ.inv.app ctx⟦b⟧

end Geometry.Skein.Collar

namespace CategoryTheory.DG.DGCat

variable {A B X Y : DG.DGCat}

def unrotate (f : A ⟶ opp.obj B) : opp.obj A ⟶ B :=
  opp.map f ≫ inv (opInvolution.step B)

instance (f : A ⟶ opp.obj B) [IsIso f] : IsIso (unrotate f) := by
  unfold unrotate
  infer_instance

@[reassoc]
lemma unrotate_step (f : A ⟶ opp.obj B) :
    unrotate f ≫ opInvolution.step B = opp.map f := by
  rw [unrotate, assoc, IsIso.inv_hom_id, comp_id]

lemma unrotate_obj {f : A ⟶ opp.obj B} (x : A.Obj) :
    (unrotate f).obj x = f.obj x :=
  obj_congr (unrotate_step f) x

lemma unrotate_sq {f : A ⟶ opp.obj B} {g : X ⟶ opp.obj Y}
    {a : A ⟶ X} {b : B ⟶ Y}
    (h : f ≫ opp.map b = a ≫ g) :
    opp.map a ≫ unrotate g = unrotate f ≫ b := by
  erw [← cancel_mono (opInvolution.step Y), assoc, unrotate_step,
    assoc, opInvolution.natural, unrotate_step_assoc,
    ← opp.map_comp, ← opp.map_comp, h]

lemma cancel_rotate {f : opp.obj A ⟶ B} {g : B ⟶ opp.obj A}
    (h : f ≫ g = 𝟙 _) :
    rotate f ≫ unrotate g = 𝟙 _ := by
  erw [← cancel_mono (opInvolution.step A), assoc, unrotate_step, rotate, assoc,
    ← opp.map_comp, h, opp.map_id, comp_id]

lemma rotate_pre (a : A ⟶ X) (f : opp.obj X ⟶ Y) :
    rotate (opp.map a ≫ f) = a ≫ rotate f := by
  erw [rotate, rotate, opp.map_comp, opInvolution.natural_assoc]

end CategoryTheory.DG.DGCat

lemma Geometry.Skein.Collar.Reflection.reflectionEquiv_close {a b : BoundaryColor h}
    (r : UnaryEmbedding a b.minus) (γ : Reflection E) :
    γ.reflectionEquiv r ≫ unrotate (γ.inv.app ctx⟦b⟧) = r.liftToClasses E := by
  rw [reflectionEquiv, rotate_pre, assoc,
    cancel_rotate (congrArg (fun f => SplitDiagram.Hom.app f ctx⟦b⟧) γ.hom_inv_id)]
  exact comp_id (r.liftToClasses E)

namespace Geometry.Skein.Collar
namespace UnaryEmbedding

variable {a b : BoundaryColor h}

def refract (r : UnaryEmbedding a b.minus) (R : Mirror F) :
    (phasedFiber F a.site).toCategory ⟶ opp.obj (phasedFiber F b.site).toCategory :=
  phasedUnary F r.unaryExpression.uno ≫ R.unrev b.site

lemma refract_close (r : UnaryEmbedding a b.minus) (R : Mirror F) :
    r.refract R ≫ unrotate (R.rev b.site) = phasedUnary F r.unaryExpression.uno := by
  erw [← cancel_mono (opInvolution.step _), assoc, unrotate_step,
    refract, assoc, R.unrev_rev]

end UnaryEmbedding

namespace SpanReflection

variable {a b : BoundaryColor h} (g : SpanReflection S R γ)
  {r : UnaryEmbedding a b.minus}
  {x : MarkedObject E a} {y : MarkedObject E b}

include g

lemma back_wire (y : MarkedObject E b) (z : MarkedObject E b.minus)
    (e : y.closedExpression.switched .minus = z.closedExpression) :
    (unrotate (R.rev b.site)).obj y.wire = z.wire := by
  have hz := obj_congr (g.raw b) y.closedExpression
  change ((g.reflectFiber b).obj y.closedExpression).wire =
    (R.rev b.site).obj y.closedExpression.wire at hz
  rw [g.closedExpression, e, y.wire_eq, z.wire_eq] at hz
  exact (unrotate_obj _).trans hz.symm

lemma back_label (y : MarkedObject E b) (z : MarkedObject E b.minus)
    (e : y.closedExpression.switched .minus = z.closedExpression) :
    (unrotate (γ.inv.app ctx⟦b⟧)).obj y.label = z.label := by
  have hz := obj_congr (g.toClasses b) y.closedExpression
  change E.closedTermValue (c := b.minus) ((g.reflectFiber b).obj y.closedExpression).erase =
    (γ.inv.app ctx⟦b⟧).obj (E.closedTermValue (c := b) y.closedExpression.erase) at hz
  rw [g.closedExpression, e, y.label_eq, z.label_eq] at hz
  exact (unrotate_obj _).trans hz.symm

omit g in
private lemma mono_obj {A B : DGCat} (f : A ⟶ B) [IsIso f] :
    Function.Injective f.obj :=
  Function.LeftInverse.injective (g := (inv f).obj) (obj_congr (IsIso.hom_inv_id f))

lemma refract_wire (e : y.closedExpression.switched .minus =
      r.sendClosedExpression x.closedExpression) :
    (r.refract R).obj x.wire = y.wire :=
  mono_obj (unrotate (R.rev b.site))
    ((obj_congr (r.refract_close R) x.wire).trans (g.back_wire y (x.send r) e).symm)

lemma reflectionEquiv_label (e : y.closedExpression.switched .minus =
      r.sendClosedExpression x.closedExpression) :
    (γ.reflectionEquiv r).obj x.label = y.label := by
  have : IsIso (γ.inv.app ctx⟦b⟧) := SplitDiagram.app_iso _
  exact mono_obj (unrotate _)
    ((obj_congr (γ.reflectionEquiv_close r) x.label).trans (g.back_label y (x.send r) e).symm)

omit g in
private lemma named_back {A B X Y : DGCat} {f : A ⟶ opp.obj B} {d : X ⟶ opp.obj Y}
    {a : A ⟶ X} {b : B ⟶ Y}
    (h : f ≫ opp.map b = a ≫ d) :
    MarkedDG.opp.map (MarkedDG.strict a) ≫ MarkedDG.strict (unrotate d) =
      MarkedDG.strict (unrotate f) ≫ MarkedDG.strict b := by
  rw [MarkedDG.opp_strict, ← MarkedDG.strict_comp, ← MarkedDG.strict_comp, unrotate_sq h]

open OAI.CategoryTheory.DG.MarkedBimodule MarkedObject
variable {K : Type*}

theorem reflectionEquiv_phaseMorphism
    (r : UnaryEmbedding a b.minus)
    (x : K → MarkedObject E a) (y : K → MarkedObject E b)
    (e : ∀ k, (y k).closedExpression.switched .minus = r.sendClosedExpression
        (x k).closedExpression)
    (f : geometricFamily F x ⟶ (geometricFamily F y).op)
    (d : classFamily x ⟶ (classFamily y).op)
    (hf : f.map = MarkedDG.strict (r.refract R))
    (hd : d.map = MarkedDG.strict (γ.reflectionEquiv r)) :
    f.markedGraph ◆ₛ (S.inducedSpan y).inv.opBimodule ≈ₛ (S.inducedSpan x).hom ◆ₛ
      d.markedGraph := by
  let z := fun k => (x k).send r
  let back : (geometricFamily F y).op ⟶ geometricFamily F z :=
    PointedDGCat.strict _ (fun k => g.back_wire (y k) (z k) (e k))
  let turn : (classFamily y).op ⟶ classFamily z :=
    PointedDGCat.strict _ (fun k => g.back_label (y k) (z k) (e k))

  have flip :
      back.markedGraph ◆ₛ (S.inducedSpan z).hom ≈ₛ (S.inducedSpan y).inv.opBimodule ◆ₛ turn.markedGraph :=
    (S.realizes_inducedSpan y).op.commutes (S.realizes_inducedSpan z)
      (PointedDGCat.strict (unrotate (g.reflectFiber b))
        (fun k => (unrotate_obj _).trans ((g.closedExpression _).trans (e k))))
      back turn
      (named_back (g.raw b))
      (named_back (g.toClasses b))
  have thru := S.send_phaseMorphism r x z (fun _ => rfl) (f ≫ back) (d ≫ turn)
    (by
      change f.map ≫ _ = _
      rw [hf]
      exact (MarkedDG.strict_comp ..).symm.trans (congrArg MarkedDG.strict (r.refract_close R)))
    (by
      change d.map ≫ _ = _
      rw [hd]
      exact (MarkedDG.strict_comp ..).symm.trans (congrArg MarkedDG.strict (γ.reflectionEquiv_close r)))
  have : IsIso (γ.inv.app ctx⟦b⟧) := SplitDiagram.app_iso _
  apply (turn.isEquivalence ((MarkedDG.dk_strict _).mpr
        (dk_iso (unrotate (γ.inv.app ctx⟦b⟧))))).cancel_right
  exact (MarkedBimodule.assoc ..).trans <|
    (flip.symm.comp_left _).trans <|
    ((PointedDGCat.markedGraph_comp f back).extend _).symm.trans <|
    thru.trans <|
    ((PointedDGCat.markedGraph_comp d turn).comp_left _).trans (MarkedBimodule.assoc ..).symm

end SpanReflection
end Geometry.Skein.Collar

open OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.FramedFamily

lemma Geometry.Skein.PhasedTangle.Insertion.unary_self
    {M : Geometry.Manifold.Collars.CollaredPiece 2} {b : Background h M}
    (f : Geometry.Skein.PhasedTangle.Unary b b) (e : (f.placements ()).f = id) (g : f.gauges () =
        1) :
    f = Geometry.Skein.CylinderMovie.selfOp b := by
  refine Insertion.ext (fun _ => e) (funext fun _ => g) ?_ ?_
  · funext a
    have := f.pull_insertRaw a ()
    rw [e, pullFrame_id] at this
    exact tangle_ext this
  · funext a
    have := f.pull_insert a ()
    rw [e, g, gaugePull_id] at this
    exact DecoratedTangle.ext this

lemma Geometry.Skein.SpatialAlgebra.phasedUnary_identity {s : PhasedSite h} (p : UnaryOp s s)
    (e : p.embedding.f = id) (F : GlobalDiagram h) :
    Geometry.Skein.SpatialAlgebra.phasedUnary F p = 𝟙 _ := by
  rw [← cancel_mono (enterPhasedFiber F s), phasedUnary_enter, Insertion.unary_self
      (Geometry.Skein.PhasedTangle.phasedUnary p) e rfl,
    push_self, comp_id, id_comp]

namespace Geometry.Skein.SeamAction

variable {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) (p : SurfacePoints h Y)

private lemma reverseAction_east (R : Mirror F)
    (M : Manifold.Collars.OrientedBody Y.toOpenManifold) (hM) :
    (boundaryPieceFlip (BoundaryPiece.ofEast M hM) false p).refract R = R.unrev (endAt M p) := by
  unfold UnaryEmbedding.refract
  have hs := phasedUnary_identity
    (s := (endAt M p).minus) (boundaryPieceFlip (BoundaryPiece.ofEast M hM) false p).unaryExpression.uno
    (by rw [UnaryEmbedding.unaryExpression_uno_e]; rfl) F
  erw [hs, id_comp]
  rfl

lemma BoundaryPiece.reversePiece_named {D : PhasePair} (m : D.Reflection) :
    (P.reversePiece m.diskAction p).markedMap = MarkedDG.strict
      ((boundaryPieceFlip P false p).refract (m.mirror h)) := by
  cases P using casesEast with | ofEast M hM =>
  exact (m.diskAction_unrev_markedMap (endAt M p)).trans (congrArg MarkedDG.strict
      (reverseAction_east p (m.mirror h) M hM).symm)

lemma BoundaryPiece.reversePiece_dk {D : PhasePair} (m : D.Reflection) :
    MarkedDG.DKEquivalence (P.reversePiece m.diskAction p).markedMap := by
  cases P using casesEast with | ofEast M hM =>
  change MarkedDG.DKEquivalence (m.diskAction.unrev (endAt M p)).markedMap
  rw [m.diskAction_unrev_markedMap, MarkedDG.dk_strict]
  exact dk_iso _

lemma reverseAction_boundaryPiece_obj (R : Mirror F)
    (w : EnhancedSewing.PhasedTangle (endAt P.neg p)) :
    ((boundaryPieceFlip P false p).refract R).obj w = P.shiftEast w := by
  cases P using BoundaryPiece.casesEast with | ofEast M hM =>
  exact obj_congr (reverseAction_east p R M hM) w

end Geometry.Skein.SeamAction

namespace Geometry.Skein.Collar.Expression.Vacuum

variable {ι : Type}
    {a a' : ι → BoundaryColor h} {b b' : BoundaryColor h}
    {t : Expression a b} {t' : Expression a' b'}

lemma across (hx : t.Vacuum) (e : a = a') (p : b = b') (q : HEq t t') :
    t'.Vacuum := by
  cases e; cases p; cases q
  exact hx

lemma switched {k : PhaseMode} (s : PhaseChange h k) {x : ClosedExpression b} (hx : x.Vacuum) :
    (x.switched s).Vacuum :=
  across (phaseChange s hx) (funext (fun i => Fin.elim0 i)) rfl (x.heq_switched s).symm

lemma of_switched {x : ClosedExpression b} (hx : (x.switched .minus).Vacuum) :
    x.Vacuum :=
  across (switched .minus hx) (funext (fun i => Fin.elim0 i)) b.minus_minus x.switched_square

lemma sendClosedExpression (p : UnaryEmbedding b b') {x : ClosedExpression b} (hx : x.Vacuum) :
    (p.sendClosedExpression x).Vacuum := by
  rw [UnaryEmbedding.sendClosedExpression, ← p.unaryExpression_act]
  apply Expression.Vacuum.placement p.placement.format
  intro i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  exact hx

lemma reflectionEquiv (f : UnaryEmbedding b b'.minus) (hf : f.Invertible) {x : ClosedExpression b}
    (hx : x.Vacuum) :
    (hf.inverseReflectionEquiv x).Vacuum := by
  apply of_switched
  rw [hf.reflectionEquiv_switched]
  exact sendClosedExpression f hx

end Geometry.Skein.Collar.Expression.Vacuum

namespace Geometry.Skein.Collar

variable {Y : Manifold.Collars.OrientedManifold 2} {P : BoundaryPiece Y} {p : SurfacePoints h Y}
    (g : SpanReflection S R γ)

abbrev Reflection.activePlacementPage
    (γ : Reflection E) (P : BoundaryPiece Y) (p : SurfacePoints h Y) :
    E.obj ctx⟦P.west p⟧ ⟶ opp.obj (E.obj ctx⟦P.east p⟧) :=
  γ.reflectionEquiv (boundaryPieceFlip P false p)

include g

lemma SpanReflection.west_seed (x : MarkedObject E (P.east p)) :
    (boundaryPieceReverse P true p x.closedExpression).wire = P.shiftWest x.wire := by
  let y := (boundaryPieceReverse P true p x.closedExpression).markedObject E
  have e : x.closedExpression = boundaryPieceReverse P false p y.closedExpression :=
    (eq_of_heq (boundaryPieceReverse_sq P true p x.closedExpression)).symm
  have k := g.refract_wire (x := y) (y := x) (r := boundaryPieceFlip P false p)
    ((congrArg (ClosedExpression.switched · .minus) e).trans (boundaryPieceReverse_switched ..))
  exact congrArg P.shiftWest
    ((reverseAction_boundaryPiece_obj P p R y.wire).symm.trans k)

def SpanReflection.west (x : MarkedObject E (P.east p)) : MarkedObject E (P.west p) :=
  ((boundaryPieceReverse P true p x.closedExpression).markedObject E).rewire (P.shiftWest x.wire)
    (g.west_seed x)

lemma SpanReflection.west_switched (x : MarkedObject E (P.east p)) :
    x.closedExpression.switched .minus =
      (boundaryPieceFlip P false p).sendClosedExpression (g.west x).closedExpression :=
  (congrArg (ClosedExpression.switched · .minus)
    (eq_of_heq (boundaryPieceReverse_sq P true p x.closedExpression)).symm).trans (boundaryPieceReverse_switched ..)

lemma SpanReflection.activePlacement_west (x : MarkedObject E (P.east p)) :
    (γ.activePlacementPage P p).obj (g.west x).label = x.label :=
  g.reflectionEquiv_label (g.west_switched x)

lemma SpanReflection.west_vacuum {x : MarkedObject E (P.east p)} (hx : x.Vacuum) :
    (g.west x).Vacuum :=
  Expression.Vacuum.reflectionEquiv _ (boundaryPieceFlip_twoWay P true p) hx

lemma SpanReflection.west_send
    {Y' : Manifold.Collars.OrientedManifold 2} {P' : BoundaryPiece Y'} {p' : SurfacePoints h Y'}
      {k : Manifold.Collars.OrientedEmbedding Y Y'}
    (f : PieceEmbedding k P P') (u : PushesMarking k p p') (x : MarkedObject E (P.east p)) :
    (g.west x).send (f.route false u) =
      g.west (x.send (f.route true u)) :=
  MarkedObject.ext (boundaryPieceReverse_route f true u _)

variable {K : Type*}

def SpanReflection.back (x : K → MarkedObject E (P.east p)) :
    MarkedObject.classFamily (g.west ∘ x) ⟶ (MarkedObject.classFamily x).op :=
  PointedDGCat.strict (γ.activePlacementPage P p) (fun _ => g.activePlacement_west _)

end Geometry.Skein.Collar

namespace Geometry.Skein.Collar.SpanReflection
open OAI.CategoryTheory.DG.MarkedBimodule MarkedObject

variable {Y : Manifold.Collars.OrientedManifold 2} {P : BoundaryPiece Y} {p : SurfacePoints h Y}
  {D : PhasePair} (m : D.Reflection)
  {S : ComparisonSpan (D.globalDiagram h) E}
  (g : SpanReflection S (m.mirror h) γ)
  {K : Type*}

theorem page
    (x : K → MarkedObject E (P.east p)) :
    (P.reversePiece m.diskAction p).markedBimodule ((geometricFamily (D.globalDiagram h)
          (g.west ∘ x)).mark) ◆ₛ
      (S.inducedSpan x).inv.opBimodule ≈ₛ
    (S.inducedSpan (g.west ∘ x)).hom ◆ₛ (g.back x).markedGraph :=
  ((PointedDGCat.markedGraph_ofQuasiFunctor (geometricFamily (D.globalDiagram h) (g.west ∘ x))
        (P.reversePiece m.diskAction p)).symm.comp_right
      (S.inducedSpan x).inv.opBimodule).trans
    (g.reflectionEquiv_phaseMorphism (boundaryPieceFlip P false p)
      (g.west ∘ x) x (fun _ => g.west_switched _)
      (PointedDGCat.ofQuasiFunctor (geometricFamily (D.globalDiagram h) (g.west ∘ x))
          (P.reversePiece m.diskAction p)) (g.back x)
      (P.reversePiece_named p m) rfl)

end Geometry.Skein.Collar.SpanReflection

end

end OAI
