import OAI.Geometry.Skein.BoundaryAction.Seam
import OAI.Geometry.Skein.CylinderAction
import OAI.Geometry.Skein.CylinderAttachments
import OAI.Geometry.Skein.SeamAction.Realization

/-!
Cylinder attachment, evaluation and the seam comparison satisfy the sewing compatibility laws.
-/

namespace OAI.Geometry.Skein.SeamAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing SpatialAlgebra Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG.GrassmannH
open Filter Skein CylinderMovie

variable {D : PhasePair} {h : PhaseMode}
  {m : D.Reflection} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  {Y : Manifold.Collars.OrientedManifold 2} {p q : SurfacePoints h Y}

abbrev BoundaryPiece.labeledObject (P : BoundaryPiece Y) (B : MarkedObject E (intervalColor q p))
    (d : SeamNormalization.Depth)
    (x : P.pieceLabel E p) : P.pieceLabel E q :=
  x.one (P.attachEast B d)

open OAI.CategoryTheory.DG.PathColor (SingleEdge)

namespace SewingAction

structure AttachmentData (r : SewingAction m E) (B : MarkedObject E (intervalColor q p))
    (d : SeamNormalization.Depth) where
  comparison (P : BoundaryPiece Y) (x : P.pieceLabel E p) :
    (P.front E).ActionInput (SingleEdge.literal q p).vertexString B.label x.label (P.labeledObject B d x).label
  action (P : BoundaryPiece Y) (x y : P.pieceLabel E p)
      (z : GrassmannHomH ((P.front E).atVertex p) x.label y.label) :
    SegalKernel.actOnClass (r.identityAction P) (comparison P y) (comparison P x) (ident _ _) z =
      via (E.map (P.attachEast B d).erased) z

variable {K : BallOperations} [HasMovieOperations] {R : FilmEvaluation K m.diskAction}

variable {r : SewingAction m E} {B : MarkedObject E (intervalColor q p)}
  {d : SeamNormalization.Depth}
  {P Q : BoundaryPiece Y}

abbrev gluedTangle (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :=
  gluingSystem.join S.split p (P.shiftWest x.wire) y.wire

structure AttachmentMovie (pr : GradedEvaluation R) (i : AttachmentData r B d)
    (a : SeamNormalization.CylinderTangle p q) (s : CupCap.SmoothCutoff)
    (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) where
  movie : WireMovie K (gluedTangle S x y)
    (gluedTangle S (P.labeledObject B d x) (Q.labeledObject B d y))
  markingDiagram : SeamNormalization.SeamMovie (S.seam h) a d (s.cup d.west d.east) movie
  action : KernelCorrespondence.ActionComparison (SingleEdge.literal q p).vertexString
    (r.pairLabel S x y) (r.pairLabel S (P.labeledObject B d x) (Q.labeledObject B d y))
    (i.comparison Q y) (i.comparison P x) (ident _ _) (GrassmannH.pure (pr.evaluate movie))

def AttachmentCompatible (r : SewingAction m E) (pr : GradedEvaluation R) : Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {p q : SurfacePoints h Y}
    (a : SeamNormalization.CylinderTangle p q) (s : CupCap.SmoothCutoff), CupCap.Covers s a.flat →
  ∃ (B : MarkedObject E (intervalColor q p)) (instructors : ∀ d, AttachmentData r B d),
    ∀ {P Q : BoundaryPiece Y} (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p),
      ∀ᶠ d in SeamNormalization.nearZero, Nonempty (AttachmentMovie pr (instructors d) a s S x y)

variable {pr : GradedEvaluation R} {i : AttachmentData r B d}
  {a : SeamNormalization.CylinderTangle p q}
  {s : CupCap.SmoothCutoff}

namespace AttachmentMovie

variable {S : Cutting P Q} {x : P.pieceLabel E p} {y : Q.pieceLabel E p}
    (t : AttachmentMovie pr i a s S x y)

lemma etch : IsMonomial ∅ (pure (pr.evaluate t.movie)) (pr.evaluate t.movie) := by
  refine monomial_gr (pr.grading _) ?_
  simp [Algebra.BigradedComplex.sign, degree, CylinderMovie.boundaryShift,
      BallGerm.GermDiagram.degree, t.markingDiagram.marks]

def comparisonMap (M : S.WholeModule m.diskAction h) :
    CompatibleMap (M.c (gluedTangle S x y) ())
      (M.c (gluedTangle S (P.labeledObject B d x) (Q.labeledObject B d y)) ()) where
  onHomology z := pr.evaluate t.movie ▷ z
  add _ _ := map_add _ _ _
  onGrassmann z := GrassmannH.pure (pr.evaluate t.movie) ▷ₕ z
  map_monomial e := t.etch.post₂ e _

lemma comparisonMap_sp {M : S.WholeModule m.diskAction h} {U : SegalKernel (Q.front E) (P.front E)}
    (school : (r.pairingData S).Corresponds M U)
    (b : SegalKernel.VertexClass U p y.label x.label) :
    (t.comparisonMap M).onGrassmann (r.evaluatePair S school x y b) =
      r.evaluatePair S school (P.labeledObject B d x) (Q.labeledObject B d y)
        (SegalKernel.actOnClass U (i.comparison Q y) (i.comparison P x) (ident _ _) b) :=
  (school.toModuleClass_actionComparison t.action b).symm

end AttachmentMovie

omit [HasMovieOperations] in
lemma AttachmentData.enroll (i : AttachmentData r B d) (P : BoundaryPiece Y)
    (x y : P.pieceLabel E p)
    (z : (m.diskAction.C (endAt P.cell p)).grassmannHom x.wire y.wire) :
    SegalKernel.actOnClass (r.identityAction P) (i.comparison P y) (i.comparison P x) (ident _ _)
        (GrassmannH.map (r.modelComparison.transferHomology x y) z) =
      GrassmannH.map (r.modelComparison.transferHomology (P.labeledObject B d x)
          (P.labeledObject B d y))
        ((m.diskAction.one (P.attachEast B d).uno).grassmannH z) := by
  rw [i.action]
  exact Grassmann.ext fun t => (r.modelComparison.transferHomology_unaryExpression
      (P.attachEast B d) _ (m.diskAction_unary_markedMap _) x y (Grassmann.coeff t z)).symm

open Manifold.TangentOrientation

section
variable {A : Manifold.Collars.OrientedBody Y.toOpenManifold}
  {e : Orientation.boundary A.toRegionOver A.orientation = Y.orientation.neg}
local notation "C" => BoundaryPiece.ofEast A e

lemma AttachmentMovie.cap {S : Cutting C C} {x y : (C).pieceLabel E p}
    (t : AttachmentMovie pr i a s S x y) (f : (m.diskAction.C (endAt A p)).cohomHom x.wire y.wire) :
    pr.evaluate t.movie ▷ (r.cap S.split).doubleMap x.wire.minus y.wire f =
      (r.cap S.split).doubleMap ((C).labeledObject B d x).wire.minus ((C).labeledObject B d y).wire
        ((m.diskAction.one ((C).attachEast B d).uno).mapCohomology f) := by
  refine CompatibleMap.square (.linear (m.diskAction.one ((C).attachEast B d).uno).mapCohomology)
    (t.comparisonMap _) ((r.cap S.split).gradedDoubleMap x.wire.minus y.wire)
    ((r.cap S.split).gradedDoubleMap ((C).labeledObject B d x).wire.minus ((C).labeledObject B d y).wire) ?_ f
  intro z
  dsimp only [DoubleModule.gradedDoubleMap, CompatibleMap.linear]
  rw [r.doubleMapSp_eq_evaluatePair S x y, r.doubleMapSp_eq_evaluatePair S ((C).labeledObject B d x) ((C).labeledObject B d y),
      t.comparisonMap_sp, i.enroll]
  rfl

lemma AttachmentMovie.compositeModule {S : Cutting P C} {T : Cutting C Q} {W : Cutting P Q}
    {x : P.pieceLabel E p} {y : (C).pieceLabel E p} {z : Q.pieceLabel E p}
    (u : AttachmentMovie pr i a s S x y) (v : AttachmentMovie pr i a s T y z)
      (w : AttachmentMovie pr i a s W x z)
    (M : S.WholeModule m.diskAction h) (N : T.WholeModule m.diskAction h)
    (f : M.cohomology (gluedTangle S x y) ()) (g : N.cohomology (gluedTangle T y z) ()) :
    pr.evaluate w.movie ▷ (r.compositeModule (seamStitch S T W) M N).pairing
        (P.shiftWest x.wire) z.wire y.wire f g =
      (r.compositeModule (seamStitch S T W) M N).pairing
        (P.shiftWest (P.labeledObject B d x).wire) (Q.labeledObject B d z).wire
          ((C).labeledObject B d y).wire
        (pr.evaluate u.movie ▷ f) (pr.evaluate v.movie ▷ g) := by
  refine CompatiblePairing.square
    ((r.compositeModule (seamStitch S T W) M N).gradedPairing (P.shiftWest x.wire) z.wire y.wire)
    ((r.compositeModule (seamStitch S T W) M N).gradedPairing
      (P.shiftWest (P.labeledObject B d x).wire) (Q.labeledObject B d z).wire ((C).labeledObject B d y).wire)
    (u.comparisonMap M) (v.comparisonMap N) (w.comparisonMap _) ?_ f g
  dsimp only [SewnModule.gradedPairing]
  intro k l
  let sM := (r.pairingData S).kernelIso M
  let sN := (r.pairingData T).kernelIso N
  obtain ⟨b, rfl⟩ := (r.evaluatePair_bij S sM x y).surjective k
  obtain ⟨c, rfl⟩ := (r.evaluatePair_bij T sN y z).surjective l
  rw [r.coupleSp, w.comparisonMap_sp, u.comparisonMap_sp, v.comparisonMap_sp, r.coupleSp]

  have hr :=
    SegalKernel.actOnClass_pairVertexClasses (P := (r.pairingData T).kernel N)
      (Q := (r.pairingData S).kernel M) (r.segal C)
    (i.comparison Q z) (i.comparison C y) (i.comparison P x) (ident _ _) (ident _ _) c b
  rw [GrassmannH.one_mul] at hr
  exact congrArg (r.evaluatePair W _ _ _) hr

end

variable {b : OpenManifold 2} {X₁ X₂ X : Manifold.Collars.OrientedManifold 3}
  {L A G : Manifold.Collars.OrientedBody b}

lemma AttachmentCompatible.activation (hR : AttachmentCompatible r pr)
    (u : Manifold.Collars.OrientedCut X A.neg A) :
    PrismEvaluation.CylinderAction pr (r.cap u) := by
  intro p q a s hs l n
  obtain ⟨B, i, h⟩ := hR a s hs
  obtain ⟨x, rfl⟩ : ∃ x : A.side.pieceLabel E p, x.wire = l := ⟨MarkedObject.ofWire E _ l, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : A.side.pieceLabel E p, y.wire = n := ⟨MarkedObject.ofWire E _ n, rfl⟩
  refine (h u.capSpan x y).mono ?_
  rintro d ⟨t⟩
  exact ⟨_, (A.side.attachEast B d).uno, t.movie, SeamNormalization.SweepLift.cup ..,
    A.side.attachEast_squeezes .., t.markingDiagram, t.cap⟩

lemma AttachmentCompatible.hinge (hR : AttachmentCompatible r pr)
    (v : CutTriple X₁ X₂ X L A G)
    (M : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h X₁))
      (N : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h X₂)) :
    BoundaryAction.RespectsSeam pr (r.compositeModule v M N) := by
  intro p q a s hs l k n
  obtain ⟨B, i, h⟩ := hR a s hs
  obtain ⟨x, rfl⟩ : ∃ x : v.leftPage.pieceLabel E p, v.leftPage.shiftWest x.wire = l :=
    ⟨MarkedObject.ofWire E _ l.minus, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : A.side.pieceLabel E p, y.wire = k := ⟨MarkedObject.ofWire E _ k, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z : v.rightPage.pieceLabel E p, z.wire = n := ⟨MarkedObject.ofWire E _ n, rfl⟩
  refine ((h v.pair x z).and ((h v.pairL x y).and (h v.pairR y z))).mono ?_
  rintro d ⟨⟨t⟩, ⟨u⟩, ⟨w⟩⟩
  exact ⟨v.leftPage.shiftWest (v.leftPage.labeledObject B d x).wire,
    (A.side.labeledObject B d y).wire, (v.rightPage.labeledObject B d z).wire,
    t.movie, u.movie, w.movie,
    ⟨_, SeamNormalization.SweepLift.cup .., t.markingDiagram⟩, ⟨_, SeamNormalization.SweepLift.cup .., u.markingDiagram⟩, ⟨_, SeamNormalization.SweepLift.cup .., w.markingDiagram⟩,
    AttachmentMovie.compositeModule u w t M N⟩

end SewingAction

end

end OAI.Geometry.Skein.SeamAction

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.GrassmannH

open _root_.CategoryTheory MonoidalCategory

variable {A B C : DG.DGCat}

lemma via_leftPt (a : A.Obj) {b b' : B.Obj} (x : GrassmannHomH B b b') :
    via (DGCat.leftPt a B) x = pair (ident _ a) x := by
  apply ((represents_rep x).via (DGCat.leftPt a B)).unique
  unfold DGCat.leftPt
  rw [Grassmann.via_comp, Grassmann.via_leftUnitor_inv, Grassmann.via_tensorHom,
      Grassmann.via_ident, Grassmann.via_id]
  exact (represents_one (BigradedDG.Morita.IndexedCategory.ofCategory A) a).pair (represents_rep x)

lemma heq_via_comp {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) {a a' : A.Obj} (x : GrassmannHomH A a a') :
    HEq (via g (via f x)) (via h x) := by
  subst h
  exact heq_of_eq (via_comp f g x).symm

end CategoryTheory.DG.GrassmannH

namespace Geometry.Skein.SeamAction

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing SpatialAlgebra Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG.GrassmannH
open Filter Skein CylinderMovie CylinderReparam

namespace Attachments

variable {D : PhasePair} {h : PhaseMode}
  {m : D.Reflection} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  {Y : Manifold.Collars.OrientedManifold 2} {p q : SurfacePoints h Y}
  (f : Attachments E)

def instructor (r : SewingAction m E) (b : MarkedObject E (intervalColor q p))
    (d : SeamNormalization.Depth) :
    r.AttachmentData b d where
  comparison P := f.insertion P d b
  action P x y z :=
    (SegalKernel.act_iff (SegalKernel.segal_diagonal (r.segal P))
      (f.insertion P d b y) (f.insertion P d b x) (ident _ _) z
      (via (E.map (P.attachEast b d).erased) z)).mpr
    ⟨via (f.boundaryAction P d b) z,
      (heq_via_comp (f.projection P d b) z).trans (heq_of_eq (via_leftPt b.label z)),
      heq_via_comp (f.apply P d b) z⟩

variable {P Q : BoundaryPiece Y}
  {K : BallOperations} [HasMovieOperations] [IntervalOperations]
  {R : FilmEvaluation K m.diskAction}
  {T : MovieEvaluation K E}

open Manifold.Cutting.ProperCut

def RespectsEvaluation (l : ReflectionData m E) (T : MovieEvaluation K E)
    (pr : GradedEvaluation R) :
    Prop :=
  ∀ {a} (z z' : MarkedObject E a) (F : WireMovie K z.wire z'.wire),
    T.evaluate z z' F = l.modelComparison.transferHomology z z' (pr.evaluate F)

variable {a : MarkedObject E (intervalColor p q)} {b : MarkedObject E (intervalColor q p)}
  (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p)
  (e : b.closedExpression = cylinderReverse _ _ a.closedExpression)
  (C : T.DualityData a b)
  {s : CupCap.SmoothCutoff}

include e f in
lemma evaluation (l : ReflectionData m E) (hseam : T.HasSeamEvaluation)
    (covers : CupCap.Covers s a.configuration.flat) :
    ∀ᶠ d in SeamNormalization.nearZero,
      ∃ F : WireMovie K (l.joint S x y).wire
          (l.joint S (P.labeledObject b d x) (Q.labeledObject b d y)).wire,
        SeamNormalization.SeamMovie (S.seam h) a.configuration d (s.cup d.west d.east) F ∧
        T.evaluatedArrow (l.joint S x y)
          (l.joint S (P.labeledObject b d x) (Q.labeledObject b d y)) F =
          (BarGluing.BundledDGHom.put C.adj.η).map (E.map (S.inclusion_active (l.west x) y d)) := by
  refine (hseam S (q := q) (l.west x) y).mono (fun d rec => ?_)
  have hz : l.joint S (P.labeledObject b d x) (Q.labeledObject b d y) =
      S.both ((l.west x).one (P.attachWest a d)) (Q.labeledObject b d y) :=
    congrArg (fun t => S.both t (Q.labeledObject b d y)) (f.west l P d e x)
  rw [hz]
  exact rec C covers (SeamNormalization.SweepLift.cup s d)

variable {l : ReflectionData m E} {pr : GradedEvaluation R}

omit [IntervalOperations] in
lemma lift (heval : RespectsEvaluation l T pr)
    (z z' : MarkedObject E (S.wholeContext h)) (F : WireMovie K z.wire z'.wire) :
    (l.labelMap S z') ◁ₕ pure (T.evaluate z z' F) =
      pure (pr.evaluate F) ▷ₕ (l.labelMap S z) := by
  rw [heval z z' F, ← GrassmannH.map_pure, l.modelComparison.transferHomology_eq]
  exact (l.modelComparison.phaseMorphism (S.wholeContext h)).realizesMap (s := z) (t := z')
    (pure (pr.evaluate F))

variable [HasTransposition] {L : PathRepFunctor} {g : ActionAndDuality E L}
  (r : g.reflection = l.reflection)

include e C in
lemma eventually_attachmentMovie (hattach : f.RespectsAttachment g l T) (hseam : T.HasSeamEvaluation)
    (heval : RespectsEvaluation l T pr)
    (covers : CupCap.Covers s a.configuration.flat) :
    ∀ᶠ d in SeamNormalization.nearZero, Nonempty (SewingAction.AttachmentMovie pr
      (f.instructor (g.sewingAction l r) b d) a.configuration s S x y) := by
  refine (f.evaluation S x y e C l hseam covers).mono ?_
  rintro d ⟨F, port, heq⟩
  have haction := hattach S x y d e C
  rw [← heq] at haction
  obtain ⟨act⟩ :=
    KernelCorrespondence.exists_actionComparison (PathColor.SingleEdge.literal q p).vertexString
    (f.insertion Q d b y) (f.insertion P d b x) (ident _ _)
    (g.test l r S x y _ rfl)
    (g.test l r S (P.labeledObject b d x) (Q.labeledObject b d y) _ rfl)
    (pure (pr.evaluate F)) haction _ .rfl
    (lift S heval (l.joint S x y) (l.joint S (P.labeledObject b d x) (Q.labeledObject b d y)) F)
  exact ⟨⟨F, port, act⟩⟩

theorem attachmentCompatible (hattach : f.RespectsAttachment g l T)
    (hdual : T.HasDuals) (hseam : T.HasSeamEvaluation) (heval : RespectsEvaluation l T pr) :
    (g.sewingAction l r).AttachmentCompatible pr := by
  intro Y p q A s covers
  obtain ⟨a, rfl⟩ : ∃ a : MarkedObject E (intervalColor p q), a.configuration = A :=
    ⟨MarkedObject.ofWire E _ (PhasedTangle.basedTangle _ (Cylinder.ofLabel A)), rfl⟩
  let b := (cylinderReverse p q a.closedExpression).markedObject E
  obtain ⟨C⟩ := hdual a b (MarkedObject.bar_intervalColorPhaseChange a b rfl)
  exact ⟨b, f.instructor (g.sewingAction l r) b,
    fun S x y => f.eventually_attachmentMovie S x y rfl C r hattach hseam heval covers⟩

end Attachments
end Geometry.Skein.SeamAction

end

end OAI
