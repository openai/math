import OAI.CategoryTheory.DG.DiagramTransport
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.CupCap.Mates
import OAI.Geometry.Skein.DiskAgreement
import OAI.Geometry.Skein.PairedProjections

/-!
Two reflected diagrams can be compared through a common target and a relation on their objects.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits
open OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupDescent
open OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}

abbrev Geometry.Skein.MirrorComparison.FramedDiagram (h : PhaseMode)
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) :=
  SplitDiagram (SpacedBoundaries h Y) DGCat

abbrev Geometry.Skein.MirrorComparison.UnframedDiagram (h : PhaseMode)
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) :=
  SplitDiagram (UnspacedBoundaries h Y) DGCat

abbrev Geometry.Skein.MirrorComparison.below :
    Geometry.Skein.MirrorComparison.UnframedDiagram h Y ⥤
      Geometry.Skein.MirrorComparison.FramedDiagram h Y :=
  (eraseSpacingS h Y).pull DGCat

abbrev Geometry.Skein.MirrorComparison.reverseFramed :
    Geometry.Skein.MirrorComparison.FramedDiagram h Y ⥤
      Geometry.Skein.MirrorComparison.FramedDiagram h Y :=
  (leadRS h Y .spaced).oppositePull

abbrev Geometry.Skein.MirrorComparison.reverseUnframed :
    Geometry.Skein.MirrorComparison.UnframedDiagram h Y ⥤
      Geometry.Skein.MirrorComparison.UnframedDiagram h Y :=
  (leadRS h Y .unspaced).oppositePull

def Geometry.Skein.MirrorComparison.forget_square
    (E : Geometry.Skein.MirrorComparison.UnframedDiagram h Y) :
    Geometry.Skein.MirrorComparison.reverseFramed.obj (Geometry.Skein.MirrorComparison.below.obj
        E) ⟶ Geometry.Skein.MirrorComparison.below.obj
      (Geometry.Skein.MirrorComparison.reverseUnframed.obj E) :=
  SplitDiagram.castHom (PreservesCuts.oppositePull_comm (leadRS ..) (leadRS ..) (eraseSpacingS ..)
      (eraseSpacingR h Y) E)

instance (E : Geometry.Skein.MirrorComparison.UnframedDiagram h Y) :
    IsIso (Geometry.Skein.MirrorComparison.forget_square E) := by
  unfold Geometry.Skein.MirrorComparison.forget_square; infer_instance

section W

variable (Y) {F : GlobalDiagram h}

abbrev Geometry.Skein.MirrorComparison.contextProjection :
    PreservesCuts (IndexedBoundary.directOperationFunctor h Y) :=
  (IndexedBoundary.directOperationFunctor_tight h Y).toPreservesCuts

abbrev Geometry.Skein.MirrorComparison.framedDiagram (F : GlobalDiagram h) :
    Geometry.Skein.MirrorComparison.FramedDiagram h Y :=
  (Geometry.Skein.MirrorComparison.contextProjection Y).pullObj (labelledDiagram F)

abbrev Geometry.Skein.MirrorComparison.inducedMirror (r : Mirror F) :=
  ((Geometry.Skein.MirrorComparison.contextProjection Y).pull DGCat).mapIso (asIso r.image.hom)

abbrev Geometry.Skein.MirrorComparison.reverseProjection :=
  (Geometry.Skein.MirrorComparison.contextProjection Y).comp (tight_minus h).toPreservesCuts

abbrev Geometry.Skein.MirrorComparison.reversalIso (F : GlobalDiagram h) :=
  (Geometry.Skein.MirrorComparison.reverseProjection Y).pullIsoObj ((leadRS h Y .spaced).comp
      (Geometry.Skein.MirrorComparison.contextProjection Y))
    (IndexedBoundary.directReversal h Y) (labelledDiagram F)

def Geometry.Skein.MirrorComparison.mirrorIso (r : Mirror F) :
    Geometry.Skein.MirrorComparison.framedDiagram Y F ≅
      Geometry.Skein.MirrorComparison.reverseFramed.obj
      (Geometry.Skein.MirrorComparison.framedDiagram Y F) :=
  Geometry.Skein.MirrorComparison.inducedMirror Y r ≪≫ (SplitDiagram.post _ DGCat.opp).mapIso
    (Geometry.Skein.MirrorComparison.reversalIso Y F)

lemma Geometry.Skein.MirrorComparison.mirrorIso_play (r : Mirror F) (x : SpacedBoundaries h Y)
    (a : ((Geometry.Skein.MirrorComparison.framedDiagram Y F).obj x).Obj)
    (i : Fin x.fiber.obj.len) (p : x.base.unop) :
    ((((Geometry.Skein.MirrorComparison.mirrorIso Y r).hom.app x).obj a) i).get p =
      DecoratedTangle.mirror (e := (x.fiber.obj.color i.rev).x.get p) ((a i.rev).get p) := rfl

end W

variable {W : Geometry.Skein.MirrorComparison.FramedDiagram h Y}

/-- A model span witnessing erasure. -/
structure Geometry.Skein.MirrorComparison.ComparisonSpan
    (W : Geometry.Skein.MirrorComparison.FramedDiagram h Y) where
  B : Geometry.Skein.MirrorComparison.FramedDiagram h Y
  E : Geometry.Skein.MirrorComparison.UnframedDiagram h Y
  main : B ⟶ W
  forgetMap : B ⟶ Geometry.Skein.MirrorComparison.below.obj E

  main_we : WeakEq main
  forgetMap_we : WeakEq forgetMap

namespace Geometry.Skein.MirrorComparison.ComparisonSpan

variable (t : ComparisonSpan W)

abbrev i (g : W ≅ reverseFramed.obj W) : reverseFramed.obj t.B ⟶ W :=
  reverseFramed.map t.main ≫ g.inv

lemma i_we (g : W ≅ reverseFramed.obj W) : WeakEq (t.i g) :=
  WeakEq.comp ((leadRS h Y .spaced).homotopical_oppositePull t.main_we) (WeakEq.iso _)

structure CofibrantPresentation [HasCofFactorization DGCat] [HasLimitsOfSize.{0, 0} DGCat]
    [HasColimitsOfSize.{0, 0} DGCat] :
    Prop where
  surj (x : SpacedBoundaries h Y) : Function.Surjective (t.main.app x).obj
  segal : t.E.Segal
  underlyingCofibrant : t.E.UnderlyingCofibrant
  cofibrant : t.E.Cofibrant

end Geometry.Skein.MirrorComparison.ComparisonSpan

/-- Cospan of equivalences over erasure. -/
structure Geometry.Skein.MirrorComparison.CommonTarget
    (t : Geometry.Skein.MirrorComparison.ComparisonSpan W) where
  T : Geometry.Skein.MirrorComparison.UnframedDiagram h Y
  negativeMap : Geometry.Skein.MirrorComparison.reverseUnframed.obj t.E ⟶ T
  positiveMap : t.E ⟶ T
  negativeMap_we : WeakEq negativeMap
  positiveMap_we : WeakEq positiveMap

namespace Geometry.Skein.MirrorComparison.CommonTarget

variable {t : ComparisonSpan W} (k : CommonTarget t)

/-- The negative leg from the foot. -/
abbrev left : reverseFramed.obj t.B ⟶ below.obj k.T :=
  reverseFramed.map t.forgetMap ≫ forget_square t.E ≫ below.map k.negativeMap

abbrev right : t.B ⟶ below.obj k.T := t.forgetMap ≫ below.map k.positiveMap

lemma left_we : WeakEq k.left :=
  WeakEq.comp ((leadRS h Y .spaced).homotopical_oppositePull t.forgetMap_we) <|
    WeakEq.comp (WeakEq.iso _) ((eraseSpacingS h Y).homotopical_pull _ k.negativeMap_we)

lemma right_we : WeakEq k.right :=
  WeakEq.comp t.forgetMap_we ((eraseSpacingS h Y).homotopical_pull _ k.positiveMap_we)

end Geometry.Skein.MirrorComparison.CommonTarget

section
open OAI.CategoryTheory.DG.RoofComparison OAI.CategoryTheory.DG.MarkedDG

variable {J : Type*} [Category* J] [HasProjections J] {B C T N : SplitDiagram J DGCat}

structure Geometry.Skein.MirrorComparison.ComparisonRelation (i : B ⟶ N) (j : C ⟶ N) (s : B ⟶ T)
    (t : C ⟶ T) where
  relation {x : J} : ComponentRelation (B.obj x) (C.obj x) (T.obj x)
  match_up {x : J} {b c p} : relation (x := x) b c p → (i.app x).obj b = (j.app x).obj c
  representsIso {x : J} {b c p} : relation (x := x) b c p → ArrowUnit.RepresentsIso ((s.app x).obj b) ((t.app x).obj c) p
  cover {x : J} (u : (N.obj x).Obj) : ∃ b c p, (i.app x).obj b = u ∧ relation (x := x) b c p
  active {x y : J} {f : x ⟶ y} (hf : Active f) :
    ComponentRelation.Map (relation (x := x)) (relation (x := y)) (B.map hf) (C.map hf) (T.map hf)
  split {x y z : J} {f : x ⟶ y} {g : x ⟶ z} (d : Cuts f g) :
    ComponentRelation.Cut (relation (x := x)) (relation (x := y)) (relation (x := z))
      (B.split d) (C.split d) (T.split d) (s.app y) (s.app z)

def Geometry.Skein.MirrorComparison.ComparisonRelation.envelopingDiagram {i : B ⟶ N} {j : C ⟶ N}
    {s : B ⟶ T} {t : C ⟶ T}
    (l : Geometry.Skein.MirrorComparison.ComparisonRelation i j s t) (wi : WeakEq i) (wj : WeakEq j)
      (ws : WeakEq s) (wt : WeakEq t) :
    RoofPair N :=
  { l with
    leftDiagram := B
    rightDiagram := C
    lowerDiagram := T
    upperLeft := i
    upperRight := j
    lowerLeft := s
    lowerRight := t
    upperLeft_we := wi
    upperRight_we := wj
    lowerLeft_we := ws
    lowerRight_we := wt }

end

namespace Geometry.Skein.MirrorComparison.CommonTarget

variable {t : ComparisonSpan W} (k : CommonTarget t) {g : W ≅ reverseFramed.obj W}

abbrev Link (g : W ≅ reverseFramed.obj W) := ComparisonRelation (t.i g) t.main k.left k.right

abbrev envelopingDiagram (l : k.Link g) : RoofPair W :=
  l.envelopingDiagram (t.i_we g) t.main_we k.left_we k.right_we

end Geometry.Skein.MirrorComparison.CommonTarget

structure Geometry.Skein.MirrorComparison.CompatibleComparison
    (t : Geometry.Skein.MirrorComparison.ComparisonSpan W)
    (g : W ≅ Geometry.Skein.MirrorComparison.reverseFramed.obj
      W) extends Geometry.Skein.MirrorComparison.CommonTarget t where
  link : toCommonTarget.Link g
  runs : Geometry.Skein.DiskDescent.AgreesOnDisks (toCommonTarget.envelopingDiagram link)

abbrev Geometry.Skein.MirrorComparison.CompatibleComparison.envelopingDiagram
    {t : Geometry.Skein.MirrorComparison.ComparisonSpan W}
    {g : W ≅ Geometry.Skein.MirrorComparison.reverseFramed.obj W}
    (f : Geometry.Skein.MirrorComparison.CompatibleComparison t g) :=
  f.toCommonTarget.envelopingDiagram f.link

end

end OAI
