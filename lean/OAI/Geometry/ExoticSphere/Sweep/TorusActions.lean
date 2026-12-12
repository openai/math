import OAI.Geometry.ExoticSphere.Sweep.BalancedProducts
import OAI.Geometry.ExoticSphere.Sweep.CollaredCuts
import OAI.Geometry.ExoticSphere.TorusCollar.Compression
import OAI.Geometry.Skein.SpatialAlgebra.CalibratedEvaluation
import OAI.Geometry.Skein.WeightedTangle.CircleSplitting
import OAI.Geometry.Skein.WeightedTangle.CrossingTheory

/-!
Lift the sweep coefficients to the torus and prove their compatibility with morphisms and strip
placements.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Sweep

open Manifold.Gluing Manifold.Cutting Set Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing
  Skein.CylinderMovie Skein.SweepTrace Sweep

namespace TorusActions

/-! Through stacking is faithful. -/

section
open Skein.PhasedTangle Skein.Cylinder Skein.CylinderReparam
variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
variable (A : CylinderAlgebra h)
attribute [local instance] intervalActions

private def Faithful {s : Background h Y.cylinder} (F : Unary s s) : Prop :=
  ∀ x y, Injective (A.send F (x := x) (y := y))

private lemma faithful_retag {s t : Background h Y.cylinder} {F : Unary s s} (e : s = t)
    (h : Faithful A F) : Faithful A (F.retag (fun _ => e) e) := by cases e; exact h

private abbrev throughSlot (e : Skein.Cylinder.Boundary h Y) :=
  slotR (joinOp (e := .unit e.src) (d := e) rfl .half) (constantDecoration e.src)

private lemma cancel {I : Type} {D : Morita.IndexedCategory I} {x y z : I}
    (u : Morita.CohomologyIso D z x) {f g : D.cohomHom x y} (r : f ⋄ u.val = g ⋄ u.val) : f =
      g := by
  have k := congrArg (· ⋄ u.inv) r
  rwa [Morita.cohomComp_assoc, Morita.cohomComp_assoc, u.inverse_laws.1, Morita.cohomComp_id,
      Morita.cohomComp_id] at k

private lemma faithful_throughSlot (e : Skein.Cylinder.Boundary h Y) :
    Faithful A (throughSlot e) := by
  intro x y f g eq
  have ef := A.leftUnit_natural f
  have eg := A.leftUnit_natural g
  rw [A.one_span] at ef eg
  have r := ef.symm.trans ((congrArg ((A.leftUnit y).val ⋄ ·) eq).trans eg)
  exact cancel (A.leftUnit x) r

private abbrev left (p q : SurfacePoints h Y) :=
  (labelOperations.stack p p q).slotR (labelOperations.straight p)

private lemma layout {p q : SurfacePoints h Y} (x : PhasedTangle (labelOperations.atQ p q)) :
    phasedUnary (left p q) = (throughSlot (label p q)).retag (fun _ => label_signature p q)
      (label_signature p q) := by
  refine Insertion.insertionSample_ext ?_ (fun _ => decoratedTangle x) ?_
  · funext _
    change (labelOperations.stack p p q).rightEmbedding =
      (joinOp (e := label p p) (d := label p q) rfl .half).placements true
    erw [show joinOp (e := label p p) (d := label p q) rfl .half =
        reindex _ both_eq_inputs from rfl,
      reindex_e]
    rfl
  · let a : ∀ i, DecoratedTangle (site (composableLabels p p q i)) :=
      Skein.PhasedTangle.both (decoratedTangle (labelOperations.straight p)) (decoratedTangle x)
    change (twoAt (composableLabels p p q) (labelOperations.stack p p q)).insert a =
      ofLabel (p := p) (q := q) (concat (constantDecoration (boundaryOfBeads p)) (toLabel (decoratedTangle x)) rfl .half)
    rw [labelOperations_stackFamily, concat_orderedStack]
    exact congrArg (ofLabel (p := p) (q := q)) (congrArg
      (OrderedStack.join (a := label p p) (b := label p q) rfl .half).op.insert
      (show (fun i => (a i).retag (composableLabels_signature p p q i).symm) =
          orderedStackPair (constantDecoration (boundaryOfBeads p)) (toLabel (decoratedTangle x)) by funext i; cases i <;> rfl))

private lemma left_faithful {R : PhasedCategories} (H : PhasedComparison R A)
    {p q : SurfacePoints h Y} (x y : PhasedTangle (labelOperations.atQ p q)) :
    Injective ((R.one (left p q)).mapCohomology (i := x) (i' := y)) := by
  have hh : Faithful A (phasedUnary (left p q)) :=
    (layout x).symm ▸ faithful_retag A (label_signature p q) (faithful_throughSlot A (label p q))
  intro f g e
  exact (H.bij x y).injective (hh (decoratedTangle x) (decoratedTangle y) <|
    (H.send _ f).symm.trans ((congrArg H.toLocal e).trans (H.send _ g)))

end

variable {rail : CylinderOps}
open AnnularWords
variable {M : Models} {p q v w : MarkedTorus M} {P : TangleCategories} {L : PhaseLift P}
  {F : Skein.SweepTrace.Sweep P}

private lemma graded_ringCoeff (F : Skein.SweepTrace.Sweep P) (x : rail.cylinderTangle p q)
    (i : ℤ) :
    Morita.Homogeneous (Morita.denominatorDegree i) (F.torusTrace M _ x.tangle i).val := by
  let c := torusEmbedding M (rail.atQ p q).site.p
  obtain ⟨m, h⟩ := (F.trace c x.tangle generator).bound
  obtain ⟨n, q⟩ := (F.trace c x.tangle generator.symm).bound
  unfold Sweep.torusTrace
  rw [h.mul_eq q]
  unfold Morita.Homogeneous
  apply Submodule.sum_mem
  intro j _
  have hj :
      Morita.denominatorDegree i = Morita.denominatorDegree j + Morita.denominatorDegree
        (i - j) := by
    ext <;> simp only [Morita.denominatorDegree, Prod.fst_add, Prod.snd_add] <;> ring
  rw [hj]
  exact (F.homogeneous c x.tangle generator j).mul (F.homogeneous c x.tangle generator.symm (i-j))

private lemma image (h : LiftsBalancedProducts L F) (x : rail.cylinderTangle p q) (i : ℤ) :
    F.torusTrace M _ x.tangle i ∈ ((L.drop (rail.atQ p q)).onEnd x).range := by
  let c := torusEmbedding M (rail.atQ p q).site.p
  obtain ⟨m, a⟩ := (F.trace c x.tangle generator).bound
  obtain ⟨n, d⟩ := (F.trace c x.tangle generator.symm).bound
  unfold Sweep.torusTrace
  rw [a.mul_eq d]
  apply Subalgebra.sum_mem
  intro j _
  have v := h c x (fun _ : Unit => generator)
    [([((), true)], j), ([((), false)], i-j)] (by rintro ⟨⟩; simp [exponent])
  simpa [evaluate] using v

variable (h : LiftsBalancedProducts L F)

private def liftedCoeff (x : rail.cylinderTangle p q) (i : ℤ) :
    (rail.cylinderCategory L.phased p q).cohomHom x x :=
  (image h x i).choose

private lemma liftedCoeff_spectator (x : rail.cylinderTangle p q) (i : ℤ) :
    (L.drop _).mapCohomology (liftedCoeff h x i) = (F.torusTrace M _ x.tangle i).val :=
  (image h x i).choose_spec

private lemma liftedCoeff_graded (x : rail.cylinderTangle p q) (i : ℤ) :
    Morita.Homogeneous (Morita.denominatorDegree i) (liftedCoeff h x i) := by
  apply (L.drop _).mapCohomology.reflects_degree (L.inj (TorusCollar.hasInterior M) x x)
  rw [liftedCoeff_spectator]
  exact graded_ringCoeff F x i

private lemma height (f : C(Band, Band)) : f.Homotopic (.id _) := by
  have : ContractibleSpace Band :=
    (convex_Ioo _ _).contractibleSpace ⟨_, (0 : Band).prop⟩
  obtain ⟨a, r⟩ := id_nullhomotopic Band
  exact (r.comp (.refl f)).trans r.symm

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

private lemma liftedCoeff_push (u : UnaryOp (rail.atQ p q) (rail.atQ v w))
    (g : Band → Band) (s : u.embedding.f = Prod.map id g)
    (x : rail.cylinderTangle p q) (i : ℤ) :
    (L.phased.one u).mapCohomology (liftedCoeff h x i) = liftedCoeff h (u.obj x) i := by
  have cg : Continuous (Prod.map (id : M.torus.X → _) g) :=
    s ▸ u.embedding.preservesOrientation.regular.contMDiff.continuous
  let t : C(Band, Band) :=
    ⟨g, (cg.comp ((continuous_const (y := ((1, 1) : M.torus.X))).prodMk continuous_id)).snd⟩
  let j : C(annulusModel.X, annulusModel.X) := (.prodMap (.id _) t)
  have hj : j.Homotopic (.id _) := .prodMap (.refl _) (height t)
  have map := F.push u.underlying (torusEmbedding M _) (torusEmbedding M _) j
    (fun z a => congrFun s ((a.1, z), a.2)) x.tangle (x := (1, 0))
  have eq :
      Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one u.underlying).onEnd x.tangle)
        (F.torusTrace M _ x.tangle) =
      F.torusTrace M _ (u.obj x).tangle := by
    unfold Sweep.torusTrace
    rw [map_mul, map, map, TorusCollar.transport_homotopic F _ hj,
        TorusCollar.transport_homotopic F _ hj]
    rfl
  apply L.inj (TorusCollar.hasInterior M) (u.obj x) (u.obj x)
  rw [L.push_one, liftedCoeff_spectator, liftedCoeff_spectator, ← eq]
  rfl

private lemma liftedCoeffL (x : rail.cylinderTangle p q) (y : rail.cylinderTangle q v) (i : ℤ) :
    (L.phased.one ((rail.stack p q v).slotL y)).mapCohomology (liftedCoeff h x i) =
      liftedCoeff h ((rail.stack p q v).obj x y) i :=
  liftedCoeff_push h _ _ (rail.stack_maps p q v).1 x i

private lemma liftedCoeffR (x : rail.cylinderTangle p q) (y : rail.cylinderTangle q v) (i : ℤ) :
    (L.phased.one ((rail.stack p q v).slotR x)).mapCohomology (liftedCoeff h y i) =
      liftedCoeff h ((rail.stack p q v).obj x y) i :=
  liftedCoeff_push h _ _ (rail.stack_maps p q v).2 y i

variable {A : CylinderAlgebra .lifted}

private def CommutesWithArrows (L : PhaseLift P) (rail : CylinderOps) (M : Models) : Prop :=
  ∀ {p q : MarkedTorus M} (x y : rail.cylinderTangle p q),
    Injective ((L.phased.one ((rail.stack p p q).slotR (rail.straight p))).mapCohomology (i := x)
        (i' := y))

private lemma central (H : PhasedComparison L.phased A) (solid : CommutesWithArrows L rail M)
    {x y : rail.cylinderTangle p q}
    (f : (rail.cylinderCategory L.phased p q).cohomHom x y) (i : ℤ) :
    f ⋄ liftedCoeff h x i = liftedCoeff h y i ⋄ f := by
  apply solid x y
  rw [Morita.QuasiFunctor.mapCohomology_mul, Morita.QuasiFunctor.mapCohomology_mul]
  rw [liftedCoeffR, liftedCoeffR, ← liftedCoeffL, ← liftedCoeffL]
  exact (TorusCollar.exchange H (rail.stack p p q)
    (liftedCoeff_graded h (rail.straight p) i) (TorusCollar.even _) f).symm

private def coefficientSystem (H : PhasedComparison L.phased A)
    (solid : CommutesWithArrows L rail M) :
    SweepSystem L.phased rail M where
  mode p i := liftedCoeff h (rail.unit p) i
  gr p i := liftedCoeff_graded h (rail.unit p) i
  natural p q x y f i := by
    exact (congrArg (f ⋄ ·)
      ((H.freezeL (rail.stack p p q) (liftedCoeff h (rail.unit p) i) x).trans (liftedCoeffL h (rail.unit p) x i))).trans <|
      (central h H solid f i).trans (congrArg (· ⋄ f)
        ((H.freezeR (rail.stack p q q) y (liftedCoeff h (rail.unit q) i)).trans (liftedCoeffR h y (rail.unit q) i)).symm)

def torusSweep (M : Models) (H : PhasedComparison L.phased A) :
    SweepSystem L.phased Skein.Cylinder.labelOperations M :=
  coefficientSystem h H (fun x y => left_faithful A H x y)

lemma agreesOnTorus (H : PhasedComparison L.phased A) : LiftsTorusTrace L F (torusSweep h M H) :=
  fun p i => liftedCoeff_spectator h (Skein.Cylinder.labelOperations.unit p) i

end TorusActions

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

lemma diskRank {A : OrdinaryTheory} (c : A.CircleSplitting) : DiskRank A where
  pure := c.pure
  unknot := by
    obtain ⟨w, h, conn, lit⟩ := FramedLink.exists_framed_unknot FramedLink.boxOrigin
    rw [← linkWire_lays h.tidy] at conn lit h
    obtain ⟨u, u', v, v', i, j, k, i', j', k', _, _, m⟩ := c.splitsConnectedFramed _ conn lit
    refine ⟨_, _, h, ⟨ShiftedCopies.pair (d := (0, -1)) (e := (0, 1))
      ⟨u, v, i, j, k⟩ ⟨u', v', i', j', k'⟩ rfl rfl m⟩⟩

open Skein.SpatialAlgebra Skein.SweepTrace
variable {S : PhasePair} {ρ : S.Reflection}

structure SweepData (p : CrossingTheory ρ) : Prop where
  linkTools : FramedLink.LinkClassification
  liftOrthogonality : S.PhaseDecomposition
  reflectedDuals : HasDualsWithReflections p.twists
  liftedDuals : IntegralDuals p.gradedTwists
  crossingRule : p.ordinary.CrossingTriangles
  framingShift : p.ordinary.TwistRelation
  tripleResolution : p.ordinary.CrossingRelations
  unknotSplitting : p.ordinary.CircleSplitting

namespace SweepData
variable {p : CrossingTheory ρ} (e : SweepData p)
include e

lemma localSweepLaws : LocalSweepLaws p.retraction p.expansion where
  integralDuals := e.reflectedDuals.hasDuals
  liftedDuals := e.liftedDuals
  liftsResolutions := p.splitsCrossings
  crossingRule := e.crossingRule
  framingShift := e.framingShift
  tripleResolution := e.tripleResolution
  linkTools := e.linkTools
  gaps := gapExistence
  diskRank := diskRank e.unknotSplitting
  respectsRescaling := p.rescalingInvariant

def bareSweep : Skein.SweepTrace.Sweep S.places := e.localSweepLaws.bareSweep

lemma agreesLocally : AgreesLocally e.bareSweep p.expansion p.collisions :=
  e.localSweepLaws.agreesLocally

lemma motionInvariant : MotionInvariant e.bareSweep := e.localSweepLaws.motionInvariant

open Skein.EnhancedSewing AnnularWords
variable (v : ρ.GaugeDecomposition)

lemma lifts_products : LiftsBalancedProducts (ρ.reflectionData v) e.bareSweep :=
  e.localSweepLaws.carries ρ v p.enhanced e.reflectedDuals e.liftOrthogonality

def torusSweep (M : Models) : Sweep.SweepSystem (ρ.reflectionData v).phased Skein.Cylinder.labelOperations M :=
  TorusActions.torusSweep (e.lifts_products v) M (ρ.cylinderRealization .lifted)

lemma agreesOnTorus (M : Models) :
    LiftsTorusTrace (ρ.reflectionData v) e.bareSweep (e.torusSweep v M) :=
  TorusActions.agreesOnTorus (e.lifts_products v) (ρ.cylinderRealization .lifted)

end SweepData
end Sweep

end

end OAI.Geometry.ExoticSphere
