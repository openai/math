import OAI.Geometry.ExoticSphere.Excision.CylinderAction
import OAI.Geometry.Skein.CupPairing
import OAI.Geometry.Skein.DescentAtVertices
import OAI.Geometry.Skein.MirrorComparison
import OAI.Geometry.Skein.MirrorComparison.Mates

/-!
Marked bend movies realize the unit and mate for the band adjunctions.
-/

/-! Use a `ComparisonProvider` and `SingletonDescent` to get the signature bend. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BandAdjunction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily Skein.PhasedTangle Skein.Cylinder
  Skein.BallGerm Skein.CylinderReparam Skein.SpatialAlgebra
open Skein.CupCap LittleDisks OAI.CategoryTheory.BigradedDG.MarkedRepresentation Skein.DiskDescent
open Skein.MirrorComparison (HasComparison ComparisonProvider)

attribute [local instance] DGCat.relativeDK

variable {K : Skein.BallOperations} {S : PhasePair}
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev CupMovie (K : Skein.BallOperations) (p q : SurfacePoints h Y)
    (a : labelOperations.cylinderTangle p q) :=
  PhasedFilm K (labelOperations.straight p) ((labelOperations.stack p q p).obj a
      (labelOperations.bar a))

variable [IntervalOperations]

section
variable (R : S.Reflection) (s : FilmEvaluation K R.diskAction) (E : CupSystem (R.mirror h))
    (p q : SurfacePoints h Y)

def Geometric (a : labelOperations.cylinderTangle p q) (w : CupMovie K p q a) : Prop :=
  RepresentsGerms (cupMovie K (e := label p q) ((MarkedRepresentation.enter R p q).obj a) .half).val
    w.toPhasedDiagram

def Marked (a : labelOperations.cylinderTangle p q) (w : CupMovie K p q a) : Prop :=
  mapH (DGCat.on (MarkedRepresentation.enter R p p) (enter_straight R p) (enter_mate R p q a))
    (s.eval w) =
    E.cup ((MarkedRepresentation.enter R p q).obj a) .half

omit [IntervalOperations] in
lemma mate_formula
    {I J L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
      {C : Morita.IndexedCategory L} {g : I × J → L}
    (m : Morita.DGFunctor A B.op) (t : ℤ)
    (G : Morita.QuasiFunctor (A ⊠ B) C g) (c : L)
    {f : I → J} (e : m.obj = f)
    (M : Morita.QuasiFunctor A B.op f) (hm : M.markedMap = MarkedDG.strict m)
    (w : ∀ i, C.cohomHom c (g (i, f i)))
    (hw : ∀ i, Morita.Homogeneous (0, t) (w i))
    (warm : HasDiagonalComparison (A := A.toCategory) (B := B.toCategory) (C := C.toCategory) m t
      G.markedMap c (fun i => g (i, f i)) (fun i => GrassmannH.pure (w i))) :
    ∃ d : Morita.DerivedEquivalence (M.bimodule.shiftQ t) (G.bimodule.split c),
      ∀ i, d.cohomMap (M.bimodule.shiftQClass t (M.mark i)) =
        G.bimodule.rightAction (j' := c) (G.mark (i, f i)) (w i) := by
  subst f
  exact criterion m t G c M hm w hw warm

theorem exists_bend
    (hot : AdmitsComparison (S.isLocal h) E (label p q))
    (charged : ∀ a, ∃ w : CupMovie K p q a,
      w.eval = (0, chargeDifference p q) ∧ w.diagram.list = [] ∧
      Geometric R p q a w ∧ Marked R s E p q a w) :
    ∃ b : labelOperations.Adjunction s p q, ∀ a,
      Geometric R p q a (b.cup a) ∧ Marked R s E p q a (b.cup a) := by
  choose u shu plu geo mark using charged
  have hgr (a : labelOperations.cylinderTangle p q) :
      Morita.Homogeneous (0, chargeDifference p q) (s.eval (u a)) :=
    shu a ▸ s.degree (u a)
  have w : HasDiagonalComparison
      (A := (labelOperations.cylinderCategory R.diskAction p q).toCategory)
      (B := (labelOperations.cylinderCategory R.diskAction q p).toCategory)
      (C := (labelOperations.cylinderCategory R.diskAction p p).toCategory)
      (MarkedRepresentation.reflection R p q) (chargeDifference p q)
      (labelOperations.mul R.diskAction p q p).markedMap
      (labelOperations.straight p)
      (fun a => (labelOperations.stack p q p).obj a (labelOperations.bar a))
      (fun a => GrassmannH.pure (s.eval (u a))) := by
    unfold AdmitsComparison at hot
    refine hot.transfer
      (MarkedRepresentation.enter R p q) (MarkedRepresentation.enter R q p) (MarkedRepresentation.enter R p p)
      (reflection_enter R p q) ?_
      (enter_straight R p) (enter_mate R p q)
      (fun a => send_plain _ _ _ _ _ (mark a))
    rw [MarkedDG.strict_tensor]
    exact enter_mul R p q p
  obtain ⟨adj, k⟩ := mate_formula
    (A := labelOperations.cylinderCategory R.diskAction p q) (B := labelOperations.cylinderCategory R.diskAction q p) (C := labelOperations.cylinderCategory R.diskAction p p)
    (MarkedRepresentation.reflection R p q) (chargeDifference p q)
    (labelOperations.mul R.diskAction p q p) (labelOperations.straight p)
    (reflection_obj R p q)
    (labelOperations.mirror R.diskAction p q) (mirror R p q)
    (fun a => s.eval (u a)) hgr w
  exact ⟨⟨adj, u, shu, plu, k⟩, fun a => ⟨geo a, mark a⟩⟩

end

theorem reflection_on_disks {F : GlobalDiagram h} (P : ComparisonProvider)
    (s : IsLocal F) {r : Mirror F} (E : CupSystem r) : HasComparison E := by
  intro I Y _
  obtain ⟨t, a, b, g, _⟩ := P.producesComparisons Y s r E
  exact ⟨t, b, a.surj, g⟩

open Skein.CylinderMovie
variable [HasMovieOperations] {R : S.Reflection} {k : CylinderModels K} (n : Calibration k R)

theorem mate (P : ComparisonProvider) (day : ∀ h, VertexDescent (S.globalDiagram h))
    (h : PhaseMode) : (n.cupPairing h).HasMate :=
  Skein.MirrorComparison.hasMate (S.isLocal h) _ (reflection_on_disks P (S.isLocal h) _) (day h)

variable [BallRealization] (rr : ReparamRefl K)

omit [IntervalOperations] in
lemma unit_movie {z : PhasedSite h} (x y : PhasedTangle z) {b : Background h z.piece}
    (e : site z = b) {u v : DecoratedTangle b}
    (ex : (decoratedTangle x).retag e = u)
    (ey : (decoratedTangle y).retag e = v)
    (m : Movie K u v) (nopins : m.val.labeledGerms = []) :
    ∃ w : PhasedFilm K x y, w.eval = Skein.CylinderMovie.degree m ∧ w.diagram.list = [] ∧
      RepresentsGerms m.val w.toPhasedDiagram ∧
      mapH (DGCat.on (enterPhasedFiber (S.globalDiagram h) z ≫ MarkedRepresentation.reindex _ e) ex
          ey)
        ((n.movieEvaluation rr).eval w) = (n.cylinderCalibration h).realize m := by
  subst b u v
  obtain ⟨w, hw, _⟩ := (moviePresentation K x y).to_ballDiagram m
  have nil : w.diagram.list = [] := List.map_eq_nil_iff.mp (hw.labeledGerms.trans nopins)
  refine ⟨w, (by rw [Skein.CylinderMovie.degree, BallRealization.degree hw.toRealizes]; rfl), nil, hw, ?_⟩
  rw [← (n.gradedEvaluation rr).via m w hw]
  change mapH (R.diskAction.C z |>.homComplex x y).id _ = _
  rw [mapH_id]
  exact n.gradedEvaluation_apply rr m

variable (P : ComparisonProvider) (day : ∀ h, SingletonDescent.{0} (S.globalDiagram h))

include P day

theorem exists_marked_bend (p q : SurfacePoints h Y) :
    ∃ b : labelOperations.Adjunction (n.movieEvaluation rr) p q, ∀ a,
      Geometric R p q a (b.cup a) ∧
      Marked R (n.movieEvaluation rr) (n.cupPairing h) p q a (b.cup a) := by
  apply exists_bend R _ (n.cupPairing h) p q
    (Skein.MirrorComparison.admissible_eye p q (S.isLocal h) _ (reflection_on_disks P (S.isLocal h) _) (day h))
  intro a
  obtain ⟨w, price, nil, geo, eq⟩ := unit_movie n rr (labelOperations.straight p)
      ((labelOperations.stack p q p).obj a (labelOperations.bar a)) (label_signature p p).symm
      (enter_straight R p) (enter_mate R p q a)
      (cupMovie K (e := label p q) ((MarkedRepresentation.enter R p q).obj a) .half) rfl
  exact ⟨w, price.trans (degreeLaw.cup ..), nil, geo, eq⟩

/-- Signature realization. -/
def markedBends : CylinderAdjunctions (n.movieEvaluation rr) where
  cylinderOps := labelOperations
  bend p q := (exists_marked_bend n rr P day p q).choose

end Excision.BandAdjunction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open OAI.CategoryTheory.DG Skein.SpatialAlgebra Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Chamber.chamberExtension

namespace BandAdjunction

theorem singletonDescent (h : PhaseMode) :
    Skein.DiskDescent.SingletonDescent (Chamber.chamberPair.globalDiagram h) :=
  Chamber.chamberExtension.singletonDescent connectedLifts h

theorem vertexDescent (h : PhaseMode) :
    Skein.DiskDescent.VertexDescent (Chamber.chamberPair.globalDiagram h) :=
  Chamber.chamberExtension.vertexSingletonDescent connectedLifts h

theorem hasMate (h : PhaseMode) : (Chamber.cylinderEvaluation.cupPairing h).HasMate :=
  mate Chamber.cylinderEvaluation Skein.MirrorComparison.comparisonProvider vertexDescent h

end BandAdjunction

def bandAdjunctions : CylinderAdjunctions cylinderAction.eval_phasedFilm :=
  BandAdjunction.markedBends Chamber.cylinderEvaluation Cylinder.reflection_compatibility
    Skein.MirrorComparison.comparisonProvider BandAdjunction.singletonDescent

end Excision

end

end OAI.Geometry.ExoticSphere
