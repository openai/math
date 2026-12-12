import OAI.Geometry.ExoticSphere.Annulus.CoreDegreeBounds
import OAI.Geometry.ExoticSphere.CuffActions.Reversal
import OAI.Geometry.ExoticSphere.Excision.ChamberSewing
import OAI.Geometry.ExoticSphere.Excision.PlacementActions
import OAI.Geometry.ExoticSphere.Jet.ArcCover
import OAI.Geometry.ExoticSphere.Jet.Diagonals
import OAI.Geometry.ExoticSphere.Jet.QuadraticCorner
import OAI.Geometry.ExoticSphere.PageEstimates.CompletedPairing
import OAI.Geometry.ExoticSphere.Pages.CablePairing
import OAI.Geometry.ExoticSphere.Pages.Checkerboard
import OAI.Geometry.ExoticSphere.Pages.CuffPairing
import OAI.Geometry.Skein.Collar.LiftedAction
import OAI.Geometry.Skein.SeamAction.CollarRescaling

/-!
The simple page lines and the stack estimate bound the bindings of the three- and four-holed pages.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing
open AnnularWords

theorem SimpleLines.annular_diagonal_bound (h) (x y : Word h) :
    JetBounds.DiagonalSupport ((SurfaceCategory Excision.phaseLift.phased h
          models.annulus).homComplex ((Annulus.parallelCores.model h).words.obj x)
        ((Annulus.parallelCores.model h).words.obj y)) :=
  Jet.ParallelCore.diagonal_bound_of_parallel Annulus.ParallelCores.coreHomSupport
    (JetBounds.lowDiagonals_of_cornerBound Jet.complementary_corner Jet.complementary_trace_bound
      Jet.alternatingTrace Jet.parallelDiagonals) h x y

theorem simple_lines : HasPositiveSimples checkerboardPages :=
  Annulus.ParallelCores.degree_zero_lines.generates_page_lines
    (SimpleLines.annular_diagonal_bound .bare) Annulus.ParallelCores.pageFamily
    Annulus.ParallelCores.compatiblePages

end Pages

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages
namespace Cuffs
open Decomposition Manifold.Collars.InteriorCuts
open PageEstimates CuffActions

theorem collar_actions : CompressionFullyFaithful Excision.phaseLift.phased :=
  fun {M N} => Excision.phaseLift.compress .lifted M N

abbrev markedCore :
    AnnularWords.AnnularModelAt Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      AnnularWords.models .lifted :=
  Annulus.parallelCores.model .lifted

abbrev unmarkedCore :
    AnnularWords.AnnularModelAt Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      AnnularWords.models .bare :=
  Annulus.parallelCores.model .bare

abbrev page (s : BoundaryCount) :
    PageResolution.PageSummands CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased
      (PageResolution.holes s) :=
  Annulus.ParallelCores.pageFamily (PageResolution.holes_short s)

theorem collar_compat (s : BoundaryCount) :
    CuffModel Annulus.MixedDiagrams.diagramActions Annulus.MixedDiagrams.diagramSystem markedCore
      unmarkedCore (page s) where
  full := Annulus.MixedDiagrams.full
  rowInvariance := Annulus.ParallelCores.diagrams.rowInvariance
  forgetPhase_fullyFaithful := forgetPhase_ff Annulus.ParallelCores.diagrams.forgetFullyFaithful
  bare := lines unmarkedCore Annulus.MixedDiagrams.full (SimpleLines.annular_diagonal_bound .bare)
  lit := lines markedCore Annulus.MixedDiagrams.full (SimpleLines.annular_diagonal_bound .lifted)
  top := simple_lines s
  aligned := Annulus.ParallelCores.compatiblePages (PageResolution.holes_short s)
  placement_injective_at_one := Annulus.ParallelCores.plate_comparison_at_one

abbrev threeCuffPage :
    PageResolution.PageSummands CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased
      2 := page .three

theorem three_cuff_compat :
    CuffModel Annulus.MixedDiagrams.diagramActions Annulus.MixedDiagrams.diagramSystem markedCore
      unmarkedCore threeCuffPage :=
  collar_compat .three

theorem three_cuff_block :
    CuffSimples pantsEnds Annulus.MixedDiagrams.diagramActions Annulus.MixedDiagrams.diagramSystem
      markedCore threeCuffPage :=
  CuffModel.cuffSimples pantsEnds three_cuff_compat

theorem three_cuff_duality :
    PageResolution.GeometricStacking Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps
      2 :=
  Checkerboard.slab_duality (PageResolution.holes_short .three).oneToThree

def threeCuffPairing : DiagonalSplitting threeCuffPage.page :=
  cablePairing threeCuffPage three_cuff_duality (Excision.Phase.placementAction .lifted)

def pairingIdentification :
    Excision.ChamberOverlap.RearComparison pantsEnds.splitCylinder threeCuffPairing :=
  cableIdentification threeCuffPage three_cuff_duality (Excision.Phase.placementAction .lifted)

theorem three_cuff_sewing :
    RealizesJointPairing (L := threeCuffPage) pantsEnds Excision.chamberSewing.gluing
      threeCuffPairing :=
  exists_cable_span threeCuffPage three_cuff_duality (Excision.Phase.placementAction .lifted)
    Excision.chamberSewing.gluing

abbrev fourCuffPage :
    PageResolution.PageSummands CategoryTheory.BigradedDG.perfectHulls Excision.phaseLift.phased
      3 := page .four

theorem four_cuff_compat :
    CuffModel Annulus.MixedDiagrams.diagramActions Annulus.MixedDiagrams.diagramSystem markedCore
      unmarkedCore fourCuffPage :=
  collar_compat .four

theorem four_cuff_block :
    CuffSimples fourHoledEnds Annulus.MixedDiagrams.diagramActions
      Annulus.MixedDiagrams.diagramSystem markedCore fourCuffPage :=
  CuffModel.cuffSimples fourHoledEnds four_cuff_compat

def fourCuffSpan : Skein.SeamAction.Cutting fourHoledEnds.eastPage fourHoledEnds.eastPage :=
  Skein.SeamAction.Cutting.standard _ _

def fourCuffSewing :
    diagonalSewing (T := fourHoledEnds) (L := fourCuffPage) Excision.chamberSewing.gluing
      fourCuffSpan :=
  EnhancedSewing.Corner.Presentation.fullSubcategory Excision.chamberSewing.gluing
    fourCuffSpan.split (entrance fourHoledEnds fourCuffPage) (entrance fourHoledEnds fourCuffPage)

def fourCuffPairing : DiagonalSplitting fourCuffPage.page :=
  pairingOfSewing (T := fourHoledEnds) (L := fourCuffPage) collar_actions fourCuffSpan
    fourCuffSewing (Excision.chamberSewing.doubleModule fourCuffSpan.split .lifted)

theorem four_cuff_sewing :
    RealizesJointPairing (L := fourCuffPage) fourHoledEnds Excision.chamberSewing.gluing
      fourCuffPairing :=
  pairingOfSewing_realizes (T := fourHoledEnds) (L := fourCuffPage) collar_actions fourCuffSpan
    fourCuffSewing (Excision.chamberSewing.doubleModule fourCuffSpan.split .lifted)

end Cuffs

def cuffBinding : (∀ n, (checkerboardPages n).val.CornerData)
  | .three => Cuffs.binding Cuffs.three_cuff_block Cuffs.threeCuffPairing
  | .four => Cuffs.binding Cuffs.four_cuff_block Cuffs.fourCuffPairing

end Pages

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.BindingBound
open Skein.EnhancedSewing Manifold.Collars.InteriorCuts Skein.SeamAction Skein.Collar
open OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
open PlanarCurves PageResolution CuffActions PageEstimates Cuffs

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
variable (fit : F.Comparison P)
variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (e : HullComparison D F P)
variable (Z : LiftedAction (D .lifted))
variable {n : ℕ} (L : PageSummands H R n) (T : ThreeEnds n)

include fit

lemma eastern_identification {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage)
    (i : MulticurveLabel n) (y : eastFullSubcategory Z S) (h : MapsEast e Z S
        (easternLabel R T i) y) :
    (pageCategory H R n).Isomorphic ((phasedPageMap T e Z S).obj y) (generator H R i) := by
  apply (Isomorphic.map (pageInclusion (P := P) T .lifted) h).trans
  let x :=
    fit.compareUnary (R.emptyBoundaryOps.one .lifted T.eastPage.chamber (PlanarCurves.slab n)
        (.refl _))
  apply (x.isomorphic (easternLabel R T i)).trans
  change (pageCategory H R n).Isomorphic (liftWire H R
    (chamberInclusion R (M := T.eastPage.chamber) (N := PlanarCurves.slab n) (.refl _) (easternLabel R T i)))
    (generator H R i)
  rw [easternLabel, chamberInclusion_inverse _ _ rfl (generatorWire i)]
  exact .refl _ _

theorem binding_bound [BarBaseChange] (c : Gluing)
    (done : ∀ a : BoundaryColor .lifted, ((D .lifted).obj ctx⟦a⟧).bundled.IsComplete)
    (joint : ∀ {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage), RealizesJoint S c)
    (cut : ∀ {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage), RealizesCut S (D .lifted))
    (easel : ∀ {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage),
        FitsPageGenerators T e Z S)
    (lines : L.page.category.PositiveGenerators L.top)
    (b : L.page.CornerData) (g : RealizesJointPairing T c (diagonalSplitting b)) :
    b.diagonal.CofiberBound 0 := by
  obtain ⟨U, S, o⟩ := g
  exact fullSubcategory_cofiberBound e Z S fit done (cut S) L.base lines b c (joint S)
    (easternLabel R T) o (fun y ys => easel S y fun i =>
      eastern_identification fit e Z T S i (y i) (ys i))

end Pages.BindingBound

end

end OAI.Geometry.ExoticSphere

/-! Supply layout and excision hypotheses for `binding_bound`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.BindingBound

open Skein.EnhancedSewing Decomposition Skein.SeamAction Skein.Collar OAI.CategoryTheory.DG
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence PageEstimates

section
variable {Y : Manifold.Collars.OrientedManifold 2} {U V : BoundaryPiece Y}

theorem joint_on_clasp (S : Cutting U V) : RealizesJoint S gluingSystem :=
  ⟨S.pair (h := .lifted) 0, (S.cutAction .lifted).map_enterZ (basepoint S) (seam S),
    S.pair_two (h := .lifted) 0⟩

theorem cut_on_clasp [BarGluing.HasBarGluing]
    {D : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat} (sound : ExcisionLaws D)
    (S : Cutting U V) : RealizesCut S D :=
  fun x y => (sound.bc S.cutFamily ⟨(), (), fun _ => seam S⟩
    (p := basepoint S) (q := basepoint S) x y).snd

end

open AnnularWords Manifold.Collars.InteriorCuts PlanarCurves PageResolution Annulus.BandDuality
  Annulus.SimpleObjects OAI.CategoryTheory.BigradedDG.Morita.BundledCategory CuffActions

variable {n : ℕ} {d : Skein.SpatialAlgebra.PhasePair} {R : d.Reflection}
    {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {r : CylinderOps}
    {F : Skein.TangleOperad.PerfectAction H R.diskAction} {P : F.action.OperadLaws}
    {l : AnnularModelAt R.diskAction r models .lifted} {k : AnnularModelAt R.diskAction r
        models .bare}
    {L : PageSummands H R.diskAction n}

theorem diagonal_bound
    [Skein.CylinderMovie.HasMovieOperations] [Skein.CylinderReparam.IntervalOperations]
      [BarGluing.HasBarGluing] [BarBaseChange]
    (M : EquivariantModel R)
    (sound : ExcisionLaws (M.completedDiagram .lifted))
    {K : Skein.BallOperations} {t : MovieEvaluation K (M.classDiagram .bare)}
    (tr : t.HasDuals)
    (fit : F.Comparison P)
    (clear : F.ExtendsPhaseErasure R.forgetfulTransport)
    (p : CuffModel F P l k L)
    (b : L.page.CornerData)
    {T : ThreeEnds n}
    (g : Cuffs.RealizesJointPairing (L := L) T gluingSystem (diagonalSplitting b)) :
    b.diagonal.CofiberBound 0 := by
  have broad :
      CategoryTheory.BigradedDG.OperadicCorrespondence.PreservesCuts
        (M.completedDiagram .bare) := by
    intro _ _ _ _ _ c
    exact (M.segalCompleted .bare c).1
  exact binding_bound fit (M.hullComparison fit) (M.liftedAction .lifted) L T gluingSystem
    (fun _ => M.complete_singleton .lifted _ (by change Nat.card (Fin 1) = 1; simp))
    (fun S => joint_on_clasp S)
    (fun S => cut_on_clasp sound S)
    (fun S => fitsPageGenerators T M fit clear (M.liftedAction .lifted) (M.liftedAction .bare) p broad tr S)
    p.top b g

end Pages.BindingBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.CylinderReparam.intervalActions

theorem cuffBinding_bound : (∀ n, (cuffBinding n).diagonal.CofiberBound 0) := by
  intro n
  cases n
  · exact BindingBound.diagonal_bound Excision.Chamber.enhancedModel
      (Excision.Seam.enhancedRigidSegal .lifted) (Excision.Seam.has_reflectedAdjoints .bare)
      Annulus.MixedDiagrams.fits (Excision.Chamber.reflection.tangleOperadClear CategoryTheory.BigradedDG.perfectHulls) Cuffs.three_cuff_compat (cuffBinding .three) Cuffs.three_cuff_sewing
  · exact BindingBound.diagonal_bound Excision.Chamber.enhancedModel
      (Excision.Seam.enhancedRigidSegal .lifted) (Excision.Seam.has_reflectedAdjoints .bare)
      Annulus.MixedDiagrams.fits (Excision.Chamber.reflection.tangleOperadClear CategoryTheory.BigradedDG.perfectHulls) Cuffs.four_cuff_compat (cuffBinding .four) Cuffs.four_cuff_sewing

end Pages

end

end OAI.Geometry.ExoticSphere
