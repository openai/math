import OAI.CategoryTheory.DG.DerivedBimodule.QuasiFunctorBaseChange
import OAI.CategoryTheory.DG.ProjectorLift.Vanishing
import OAI.Geometry.ExoticSphere.Charge.CableCoefficient
import OAI.Geometry.ExoticSphere.Charge.CapCoefficients
import OAI.Geometry.ExoticSphere.Charge.ChargeBlocks
import OAI.Geometry.ExoticSphere.Charge.ExteriorSewing
import OAI.Geometry.ExoticSphere.Charge.HandleCoefficients
import OAI.Geometry.ExoticSphere.Excision.RegionComparison
import OAI.Geometry.ExoticSphere.Width.JointCap

/-!
The matching idempotent projects the localized exterior pairing onto the cap with its handle and
cable coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge

set_option backward.isDefEq.respectTransparency false in
def polygonAction : Collar.MatchingAction localizedCollars.annular.parameter :=
  Polygon.matchingAction (Excision.Phase.algebraAction .lifted) localizedCollars.annular
    Localization.diagonal_commutes
    (Polygon.invariant Localization.collarLocalization Localization.diagonal_commutes)
      CategoryTheory.BigradedDG.moduleLocalization

end Charge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace Charge.ExteriorSewing

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG.Morita.Pointed Skein.EnhancedSewing
  Decomposition Sweep ExteriorAction Skein.Collar Skein.SeamAction Excision.ChamberSquare
open Skein.SpatialAlgebra EasternComparison

section
open OAI.CategoryTheory.DG.ProjectorLift OAI.CategoryTheory.DG.ProjectorLift.BimoduleClass
variable {X Y Z : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}

lemma comp_preserves_generator {u : Y.dgc ⟶ Z.dgc} (g : ProjectorLift.BeckChevalleyFactorization u)
    (q : KernelClass X Y) (q' : KernelClass Y X)
    (r : q ≫ᶜ q' = KernelClass.unit X) (l : q' ≫ᶜ q = KernelClass.unit Y)
    (m : u.obj Y.basepoint = Z.basepoint) :
    PreservesGenerator (q ≫ᶜ (PointedFunctor.strict Y Z u m).kernel) := by
  rw [PreservesGenerator, forgetMark_comp, forgetMark_strict]
  refine PreservesVanishingOnRetracts.hasAcyclicAdjoint ?_ (q' := forgetMark q')
    (by rw [← forgetMark_comp, r, forgetMark_unit])
    (by rw [← forgetMark_comp, l, forgetMark_unit])
  exact g.preservesVanishing.preservesVanishingOnRetracts

lemma preservesGenerator_gap {R S : Excision.ChamberSquare.PointedCategory}
    (f : R ⟶ S) (g : ProjectorLift.BeckChevalleyFactorization f.right)
    {J : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
      (w : PointedFunctor (underlyingPointed R) J) (hw : w.IsMoritaEquivalence)
    {D : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory} (m : PointedFunctor D J)
      (hm : m.IsMoritaEquivalence) :
    PreservesGenerator (m.kernel ≫ᶜ w.rightAdjoint ≫ᶜ (PointedFunctor.underlyingPointedMap
          f).kernel) := by
  rw [←KernelClass.assoc]
  refine comp_preserves_generator g _ (w.kernel ≫ᶜ m.rightAdjoint) ?_ ?_ _

  · rw [KernelClass.assoc, ←KernelClass.assoc w.rightAdjoint, hw.rightAdjoint_kernel,
        KernelClass.unit_compose, hm.kernel_rightAdjoint]
  · rw [KernelClass.assoc, ←KernelClass.assoc m.rightAdjoint, hm.rightAdjoint_kernel,
        KernelClass.unit_compose, hw.kernel_rightAdjoint]

end

variable [HasTransposition]

section
variable {N : Type} {A : AlgebraDiagram N DGCat} {v : N} {ε : N → ℤ}
    {X Y : PointedAction A v} {T : MarkedPairing ε X Y}
    {p q : PointedSquare} {g : SquareMap p q}
    {a : q.T ⟶ Y.markedCategory} {b : q.Z ⟶ T.pointedTarget}

lemma preservesGenerator_restriction (k : InducedAction T g a b)
    {D : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
      (m : PointedFunctor D Y.pointedCategory) (hm : m.IsMoritaEquivalence) :
    PreservesGenerator (m.kernel ≫ᶜ k.comparisonSquare.actionKernel) :=
  preservesGenerator_gap p.east k.bcFactorization _ (morita_pointed _ k.morita) m hm

end

open OAI.CategoryTheory.DG.SubsetIndex EasternComparison.SpanComposition.Three
variable {D : PhasePair} {μ : D.Reflection} {r : HeightSplitting}
variable [ContinuousTensor DGCat] [MatchingAcyclicity DGCat] [BarGluing.HasBarGluing]

section
variable {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat} (A : RegionComparison μ E)

lemma preservesGenerator_alignment {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
    (S : Cutting P Q)
    (ff : ExtendsFullyFaithful A.realization) {X :
        CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    (j : PointedFunctor X (pageAction E Q).pointedCategory) (hm : j.IsMoritaEquivalence) :
    PreservesGenerator (j.kernel ≫ᶜ (A.comparisonOfExtension S ff).actionKernel) := by
  unfold RegionComparison.comparisonOfExtension RegionComparison.comparisonSquare
  exact preservesGenerator_restriction _ j hm

lemma preservesGenerator_projection (w : BoundaryCuts r.polygon)
    (ff : ExtendsFullyFaithful A.realization) :
    PreservesGenerator ((m A.realizationData r).kernel ≫ᶜ (A.restrictedGluing w ff).u) :=
  preservesGenerator_alignment A w.pairL ff (m A.realizationData r)
    (pagePointedEquivalence (A.realizationData).toReflectionData (mid r)).iso.morita

end

variable (C : SewingOperations μ) (A : RegionComparison μ (C.diagram .lifted))
variable {K : Skein.BallOperations} {Q : FilmEvaluation K μ.diskAction}
  {P : SeamDecomposition r} {b : BarDecomposition P} {c : CapDecomposition b}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows μ.diskAction e}
  (β : Width.PageLocalization s e σ)

def projectorComparison [BarBaseChange] [DerivedBimodule.HasCofModel
      CategoryTheory.BigradedDG.Morita.DGAlgebra]
    (ff : ExtendsFullyFaithful A.realization)
    (align : C.sewingAction .lifted = A.realizationData)
    (hs : s.sewing = C.sewing)
    (k : KernelClass (pointedMatch μ.diskAction r) (pointedMatch μ.diskAction r))
      (hk : k.Projector) :
    ExteriorProjection (A.comparisonData C β ff align hs) k := by
  unfold RegionComparison.comparisonData FullyFaithfulComparison.comparisonData
  exact exteriorProjection (negativeRestriction _ _ (preservesGenerator_projection A
        (s.polygonGluing r) ff) _ hk) ..

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.ExteriorSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Skein.EnhancedSewing AnnularWords Decomposition Sweep Collar ExteriorAction
open Skein.SpatialAlgebra Skein.Collar Skein.SeamAction
open EasternComparison

abbrev sewingDiagram {D : PhasePair} {μ : D.Reflection} (m : EquivariantModel μ) :=
  m.realization Seams.Sewing.restrictedDecomposition .lifted

variable {D : PhasePair} {μ : D.Reflection}

section
open OAI.CategoryTheory.DG Excision.ChamberSquare SlotAction

theorem extend (L : PathRepFunctor) : ExtendsFullyFaithful L :=
  fun r s u h => L.quasi_ff r s u (fun _ => h _)

variable {E' : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    (A : RegionComparison μ E') (w : BoundaryCuts heightSplitting.polygon)

theorem full_cut_square_eq :
    A.realizationDiagram w = Seams.Sewing.FullCut.boundarySquare w
      (.direct A.regionData.modelComparison) :=
  rfl

theorem deck_compatible (m : EquivariantModel μ) (sun : CoverGeneratedLocal
      (CategoryTheory.DG.HasObjectLabels.labelledDiagram (D.globalDiagram .lifted)))
    (v : SlotEmbedding models Seams.decomposition) :
    Nonempty (VacuumCompatibility (sewingDiagram m) v ((A.realizationDiagram w).boundaryMap
          μ)) := by
  rw [full_cut_square_eq]
  exact Seams.Sewing.FullCut.compatibleDiagrams w m derivesOpposite sun
    (.direct A.regionData.modelComparison) v

end

variable (C : SewingOperations μ) (A : RegionComparison μ (C.diagram .lifted))
    (align : C.sewingAction .lifted = A.realizationData)
    {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
        (vacuumEnd models μ.diskAction) ()}
    {F : CollarData H rail pin Seams.decomposition}
    {w : Slot → TorusCollar models heightSplitting.positiveBoundary}
    (N : SewingData F (Y := heightSplitting.Y.withoutBoundary) w Set.univ)
    {K : Skein.BallOperations} {Q : FilmEvaluation K μ.diskAction} {s : Detection.SewnEvaluation Q}
    {bars : BarDecomposition Seams.decomposition} {c : CapDecomposition bars} {e : EastCharts c}
    {σ : Width.PageRows μ.diskAction e} (β : Width.PageLocalization s e σ)
    (hs : s.sewing = C.sewing)
    (b : Morita.FractionCalculus)

include align hs

def ofAlignment :
    ExteriorComparison N β :=
  assembleComparison bcCancellation b N (A.comparisonData C β (extend A.realization) align hs)
    (pairingIdentity_extended ..) (projectorComparison C A β _ align hs)

lemma comparison_compatible (m : EquivariantModel μ) (sun : CoverGeneratedLocal
      (CategoryTheory.DG.HasObjectLabels.labelledDiagram (D.globalDiagram .lifted)))
    (v : SlotEmbedding models Seams.decomposition) :
    Nonempty (SlotAction.VacuumCompatibility (sewingDiagram m) v
        (ofAlignment C A align N β hs b).actionDiagram) :=
  deck_compatible A _ m sun v

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere

/-! ## East localization, at the chosen model -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

namespace Charge
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Skein.EnhancedSewing AnnularWords Decomposition Sweep Collar

namespace ExteriorSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

def exteriorComparison : ExteriorComparison chargeSewing.full Width.jointCapChange :=
  ofAlignment Excision.Pasting.sewingModel Excision.Pasting.regionComparison rfl chargeSewing.full
    Width.jointCapChange rfl moduleLocalization

lemma diagram_compatible (v : ExteriorAction.SlotEmbedding models Seams.decomposition) :
    Nonempty (SlotAction.VacuumCompatibility (sewingDiagram Excision.Chamber.enhancedModel) v
        exteriorComparison.actionDiagram) :=
  comparison_compatible Excision.Pasting.sewingModel Excision.Pasting.regionComparison rfl
    chargeSewing.full Width.jointCapChange rfl moduleLocalization Excision.Chamber.enhancedModel
    (Skein.SpatialAlgebra.CoverGeneratedLocal.labelledDiagram
        (Excision.Chamber.chamberExtension.covered .lifted)
        (Excision.Chamber.chamberPair.isLocal .lifted)) v

end ExteriorSewing

def easternLocalization :
    InducedModule chargeSewing.full
      (Morita.restrictRight (underlyingWire _ (Annulus.TorusCharts.charts
              Annulus.parallelCores.models).window) (emptyThinWire Excision.phaseLift.phased
            Excision.bandAdjunctions.cylinderOps _) Width.jointCapChange.easternModule) :=
  ExteriorSewing.exteriorComparison.extension

end Charge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open Skein.SpatialAlgebra Skein.PhasedTangle Decomposition Skein.EnhancedSewing Diagonal
open OAI.CategoryTheory.DG.DGCat Functor.LaxMonoidal
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp opp_strict)

set_option maxHeartbeats 20000

private structure MarkedChamber where
  chamber : Manifold.Collars.CollaredPiece 2
  site : Background .lifted chamber
  object : DecoratedTangle site

private abbrev Pairing (f : Bool → MarkedChamber) (t : MarkedChamber) :=
  Insertion (fun i => (f i).site) t.site

private def MarkedChamber.turn (t : MarkedChamber) : MarkedChamber := ⟨_, _, t.object.opposite⟩

private lemma action_heq {F : GlobalDiagram .lifted} (s : IsLocal F)
    (f g : Bool → MarkedChamber) (t : MarkedChamber) (p : Pairing f t) (q : Pairing g t)
    (fp : p.insert (fun i => (f i).object) = t.object)
    (gq : q.insert (fun i => (g i).object) = t.object)
    (h : f = g) (k : ∀ i, HEq (p.placements i) (q.placements i)) :
    HEq (s.pair p) (s.pair q) := by
  subst g
  have : p = q :=
    Insertion.insertionSample_ext (funext fun i => eq_of_heq (k i)) _ (fp.trans gq.symm)
  subst q; rfl

variable {M N K : Manifold.Collars.CollaredPiece 2}

private abbrev vacuumChamber (M : Manifold.Collars.CollaredPiece 2) : MarkedChamber :=
  ⟨_, site (nil .lifted M), decoratedTangle emptyTangle⟩

private abbrev vacuumPair (M N : Manifold.Collars.CollaredPiece 2) :
    ∀ i, DecoratedTangle (paired (nil .lifted M) (nil .lifted N) i) :=
  both (vacuumChamber M).object (vacuumChamber N).object

private abbrev pairedChambers (M N : Manifold.Collars.CollaredPiece 2) (i : Bool) : MarkedChamber :=
  ⟨_, _, vacuumPair M N i⟩

private abbrev binaryOperation (p : BinaryPlacement M N K) :=
  emptyInsertions.binaryOp .lifted M N K p

private abbrev binaryPairing (p : BinaryPlacement M N K) :
    Pairing (pairedChambers M N) (vacuumChamber K) :=
  phasedBinary (binaryOperation p)

private lemma preserves_vacuum (p : BinaryPlacement M N K) :
    (binaryPairing p).insert (vacuumPair M N) = (vacuumChamber K).object :=
  congrArg decoratedTangle (emptyInsertions.binary_empty .lifted M N K p)

private lemma neg_pairing_eq {F : GlobalDiagram .lifted} (s : IsLocal F)
    (p : BinaryPlacement M N K) :
    s.pair (binaryPairing p).opposite = s.pair (binaryPairing (Coefficients.negative p)) :=
  eq_of_heq (action_heq s (fun i => (pairedChambers M N i).turn) (pairedChambers M.neg N.neg)
      (vacuumChamber K.neg)
    (binaryPairing p).opposite (binaryPairing (Coefficients.negative p))
      (congrArg DecoratedTangle.opposite (preserves_vacuum p))
    (preserves_vacuum (Coefficients.negative p)) (funext (both rfl rfl)) (both (by rfl) (by rfl)))

section
variable {A B C X Y Z D : DGCat}
variable {A' B' C' X' Y' Z' D' : DGCat}

private lemma tensor_naturality
    (m : X.marked ⊗ Y.marked ⟶ Z.marked) (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ Z) [IsIso c]
    {m' : X'.marked ⊗ Y'.marked ⟶ Z'.marked}
    {a' : A' ⟶ X'} {b' : B' ⟶ Y'} {c' : C' ⟶ Z'} [IsIso c']
    {u : A ⟶ DGCat.opp.obj A'} {v : B ⟶ DGCat.opp.obj B'} {w : C ⟶ DGCat.opp.obj C'}
    {x : X ⟶ DGCat.opp.obj X'} {y : Y ⟶ DGCat.opp.obj Y'} {z : Z ⟶ DGCat.opp.obj Z'}
    (p : u ≫ DGCat.opp.map a' = a ≫ x)
    (q : v ≫ DGCat.opp.map b' = b ≫ y)
    (r : w ≫ DGCat.opp.map c' = c ≫ z)
    (h : m ≫ strict z =
      (strict x ⊗ₘ strict y) ≫ μ MarkedDG.opp X'.marked Y'.marked ≫ MarkedDG.opp.map m') :
    pairAtFiber m a b c ≫ strict w =
      (strict u ⊗ₘ strict v) ≫ μ MarkedDG.opp A'.marked B'.marked ≫
        MarkedDG.opp.map (pairAtFiber m' a' b' c') := by
  rw [← cancel_mono (strict (DGCat.opp.map c')), assoc, ← strict_comp, r, strict_comp,
    pairAtFiber_comp_assoc, h, assoc, assoc, ← opp_strict, ← MarkedDG.opp.map_comp,
    pairAtFiber_comp m' a' b' c', MarkedDG.opp.map_comp, ← μ_natural_assoc,
    opp_strict, opp_strict,
    ← assoc, ← assoc (strict u ⊗ₘ _), tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, ← strict_comp, ← strict_comp,
    ← p, ← q, strict_comp, strict_comp]

end

variable {F : GlobalDiagram .lifted}

private abbrev vacuumCategory (F : GlobalDiagram .lifted) (M : Manifold.Collars.CollaredPiece 2) :=
  (phasedFiber F (nil .lifted M)).indexed

private lemma reflect_binary (s : IsLocal F) (u : Mirror F) (p : BinaryPlacement M N K) :
    s.phasedBinary (binaryOperation p) ≫ strict (u.rev (nil .lifted K)) =
      (strict (u.rev (nil .lifted M)) ⊗ₘ strict (u.rev (nil .lifted N))) ≫
      μ MarkedDG.opp (vacuumCategory F M.neg) (vacuumCategory F N.neg) ≫
      MarkedDG.opp.map (s.phasedBinary (binaryOperation (Coefficients.negative p))) := by
  have h := ReflectedMap.pair u.hom s s (binaryPairing p)
  rw [neg_pairing_eq] at h
  exact tensor_naturality _ _ _ _ (u.rev_enter (nil .lifted M)) (u.rev_enter (nil .lifted N))
    (u.rev_enter (nil .lifted K)) h

open OAI.CategoryTheory.BigradedDG.Morita.Pointed ExteriorAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

private lemma realizes_of_eq {X Y : PointedCategory} {a : X → Y}
    (f : CategoryTheory.BigradedDG.Morita.QuasiFunctor X.A Y.A a)
    (h : a X.basepoint = Y.basepoint) {g : X.marked ⟶ Y.marked} (e : f.markedMap = g) :
    (PointedFunctor.of X Y f h).Presents g := by
  subst g
  exact ⟨h, PointedFunctor.marked_arrow ..⟩

variable {S : PhasePair} (R : S.Reflection)

private abbrev vacuumCorner (M : Manifold.Collars.CollaredPiece 2) :=
  atObject (R.diskAction.emptyBoundaryCategory .lifted M) emptyTangle

private def reflect (M : Manifold.Collars.CollaredPiece 2) :
    PointedFunctor (vacuumCorner R M) (vacuumCorner R M.neg).op :=
  .of _ _ (R.diskAction.rev (nil .lifted M)) rfl

private def unreflect (M : Manifold.Collars.CollaredPiece 2) :
    PointedFunctor (vacuumCorner R M.neg) (vacuumCorner R M).op :=
  .of _ _ (R.diskAction.unrev (nil .lifted M)) rfl

private def binary (p : BinaryPlacement M N K) :
    PointedFunctor ((vacuumCorner R M).tensor (vacuumCorner R N)) (vacuumCorner R K) :=
  .of _ _ (R.diskAction.binaryOp (binaryOperation p)) (emptyInsertions.binary_empty ..)

private lemma reflect_realizes (M : Manifold.Collars.CollaredPiece 2) :
    (Coefficients.reflect R M).Presents (strict ((R.mirror .lifted).rev (nil .lifted M))) :=
  realizes_of_eq _ _ (R.diskAction_rev_markedMap (nil .lifted M))

private lemma unreflect_realizes (M : Manifold.Collars.CollaredPiece 2) :
    (unreflect R M).Presents (strict ((R.mirror .lifted).unrev (nil .lifted M))) :=
  realizes_of_eq _ _ (R.diskAction_unrev_markedMap (nil .lifted M))

private lemma binary_realizes (p : BinaryPlacement M N K) :
    (binary R p).Presents ((S.isLocal .lifted).phasedBinary (binaryOperation p)) :=
  realizes_of_eq _ _ (R.diskAction_binary_markedMap (binaryOperation p))

private lemma reflect_cornerMap (M : Manifold.Collars.CollaredPiece 2) :
    (Coefficients.reflect R M).onBasepointEnd = reflection R.diskAction M :=
  PointedFunctor.onBasepointEnd_of ..

private lemma unreflect_cornerMap (M : Manifold.Collars.CollaredPiece 2) :
    (unreflect R M).onBasepointEnd = oppositeIdentification R.diskAction M :=
  PointedFunctor.onBasepointEnd_of ..

private lemma binary_cornerMap (p : BinaryPlacement M N K) :
    (binary R p).onBasepointEnd = binaryMap R.diskAction p :=
  PointedFunctor.onBasepointEnd_of ..

private lemma reflection_monoidal (p : BinaryPlacement M N K) :
    binary R p ≫ᵥ Coefficients.reflect R K =
      (Coefficients.reflect R M).tensor (Coefficients.reflect R N) ≫ᵥ opTensorEquiv _ _ ≫ᵥ
        (binary R (Coefficients.negative p)).op :=
  ((binary_realizes R p).compose (reflect_realizes R K)).eq
    (((reflect_realizes R M).tensor (reflect_realizes R N)).compose
    ((realizes_opTensorEquiv ..).compose (op_realizes (binary_realizes R (Coefficients.negative p)))))
    (reflect_binary (S.isLocal .lifted) (R.mirror .lifted) p)

private lemma twice_realizes (X : PointedCategory) :
    X.doubleOpposite.Presents (strict (DGCat.oppSquare.hom.app X.dgc)) :=
  ⟨rfl, PointedFunctor.marked_strict ..⟩

private lemma reflection_twice (M : Manifold.Collars.CollaredPiece 2) :
    Coefficients.reflect R M ≫ᵥ (unreflect R M).op = (vacuumCorner R M).doubleOpposite := by
  refine ((reflect_realizes R M).compose (op_realizes (unreflect_realizes R M))).eq
    (twice_realizes _) ?_
  erw [opp_strict, ← strict_comp, (R.mirror .lifted).rev_unrev]
  rfl

private lemma corner_iso {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J} {a : I → J}
    (f : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B a) (h : f.FullyFaithful) (i : I) :
    (f.toEnd i (a i) rfl).algebraClass.IsIso :=
  (CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_isIso _).mpr (fun _ _ => h i i)

lemma reflectionLaws : ReflectionLaws R.diskAction where
  toReflectionNaturality := reflectionNaturality R
  reflection_iso M := corner_iso _ (R.diskAction.revFF _) _
  binary_compat p := by
    have t := congrArg PointedFunctor.onBasepointEnd (reflection_monoidal R p)
    simp only [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_tensor,
        cornerMap_opTensorEquiv, cornerMap_op, binary_cornerMap, reflect_cornerMap] at t
    exact t
  reflection_comp M := by
    have t := congrArg PointedFunctor.onBasepointEnd (reflection_twice R M)
    simp only [PointedFunctor.onBasepointEnd_compose, cornerMap_op, cornerMap_twice,
        reflect_cornerMap, unreflect_cornerMap] at t
    exact t

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.MatchProjection
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open Skein.EnhancedSewing Decomposition Sweep AnnularWords Collar ExteriorAction
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open ExteriorSewing

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {R : PhasedCategories} {m : Models} {w : Slot → TorusCollar m r.positiveBoundary}
variable {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
    (vacuumEnd m R) ()}
variable {F : CollarData H rail pin P}
variable {N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ}
variable {d : BoundaryMap R r} {v : SlotEmbedding m P}

attribute [local irreducible] KernelClass.compose

lemma restriction_eq_of_local {board : LocalizedSquare N v d} {pier : BcFactorization d}
    {n : Morita.PointedRightModule N.algebra ()} {obs : KernelClass atObjectUnit
        (alg (slotAlgebra R r).op)}
    (hs : ExteriorFractions board pier n obs)
    (hp : InvertsSlot board.respectsVariablesEvaluation obs) :
    n.kernelClass ≫ᶜ (exteriorAction N pier).asPointedFunctor.rightAdjoint = obs := by
  symm
  apply KernelClass.LocalizesRight.eq hs
  obtain ⟨p, rfl, u⟩ := hp
  rintro _ ⟨x, m, rfl⟩
  exact KernelClass.invertsR_iff.mpr fun _ => u x (separate_good _ m)

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R} {s : Detection.SewnEvaluation Q}
variable {bars : BarDecomposition P} {c : CapDecomposition bars} {e : EastCharts c}
variable {σ : Width.PageRows R e} {β : Width.PageLocalization s e σ}

variable {h : HandleCoefficients F bars} {u : CableCoefficient F}
  {p : MatchingAction F.annular.parameter}

def projectedCap (M : ExteriorComparison N β)
    (b : Morita.FractionCalculus) (T : TorusLines F.annular) (hs : CentralDegreeZero
        (Morita.toEnd pin.val))
    (board : LocalizedSquare N v M.actionDiagram)
    (k : MatchComparison β v h u p) :
    DiagonalProjection M.extension h u p := by
  let pass := M.projection board _ (through_projector (f := evaluationOfAction F hs)
    k.meet.join k.meet.join_fullyFaithful (k.meet.hasUnitRetract_join b T) b)
  have glow := M.restriction.localizedPairing hs k b
  have read :=
    restriction_eq_of_local pass.fractions (glow.invertsSlot (board.respectsVariables hs))
  exact ⟨pass.target, pass.path, glow.matchedCapDecomposition N.slot pass.target _ read
      (board.commutes_slot _)⟩

def ofExteriorComparison (M : ExteriorComparison N β)
    (b : Morita.FractionCalculus) (T : TorusLines F.annular) (hs : CentralDegreeZero
        (Morita.toEnd pin.val))
    (board : ∀ v : SlotEmbedding m P, Nonempty (LocalizedSquare N v M.actionDiagram))
    (welcome_ : Σ v : SlotEmbedding m P, MatchComparison β v h u p) :
    DiagonalProjection M.extension h u p :=
  projectedCap M b T hs (board welcome_.fst).some welcome_.snd

end Charge.MatchProjection

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

namespace Charge

open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

namespace MatchProjection

theorem reflection_compatible : Coefficients.ReflectionLaws Excision.phaseLift.phased :=
  without_expected_type Coefficients.reflectionLaws Excision.Chamber.reflection

def coefficientComparisons :
    ExteriorAction.MatchComparison Width.jointCapChange Polygon.slotDiagram handleCoefficients
      cableCoefficient polygonAction :=
  without_expected_type
    Coefficients.coefficients (L := Excision.phaseLift) (F := Width.PageSeries.sweepHypotheses)
      (Excision.Phase.placementAction .lifted) Width.jointCapChange localizedCollars
      Localization.diagonal_commutes CategoryTheory.BigradedDG.moduleLocalization
      Cable.pairAlgebra Handle.sweepData (Polygon.invariant Localization.collarLocalization
          Localization.diagonal_commutes) reflection_compatible

lemma exists_sewing_comparison (v : ExteriorAction.SlotEmbedding AnnularWords.models
      Decomposition.Seams.decomposition) :
    Nonempty (ExteriorAction.LocalizedSquare chargeSewing.full v
        ExteriorSewing.exteriorComparison.actionDiagram) :=
  Vacuum.vacuum_blocks.nonempty_localizedSquare (ExteriorSewing.diagram_compatible v).some

lemma trace_regular {R : PhasedCategories} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    {rail : CylinderOps} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
      (AnnularWords.vacuumEnd AnnularWords.models R) ()}
    (w : Collar.AnnularAction H rail pin) (h : Diagonal.CentralParameter w) :
    CategoryTheory.BigradedDG.Morita.TensorFractions.CentralDegreeZero
      (CategoryTheory.BigradedDG.Morita.toEnd pin.val) := by
  rw [← w.pinned]
  exact h

end MatchProjection

def matchedCap :
    Collar.DiagonalProjection easternLocalization handleCoefficients cableCoefficient
      polygonAction :=
  without_expected_type
    MatchProjection.ofExteriorComparison (h := handleCoefficients) (u := cableCoefficient)
      (p := polygonAction) ExteriorSewing.exteriorComparison
      CategoryTheory.BigradedDG.moduleLocalization torusLines
      (MatchProjection.trace_regular localizedCollars.annular Localization.diagonal_commutes)
        MatchProjection.exists_sewing_comparison ⟨Polygon.slotDiagram,
          MatchProjection.coefficientComparisons⟩

end Charge

end

end OAI.Geometry.ExoticSphere
