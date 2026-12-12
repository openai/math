import OAI.Geometry.ExoticSphere.CuffActions.CuffCategory
import OAI.Geometry.ExoticSphere.PageEstimates.ChamberCompression
import OAI.Geometry.ExoticSphere.VacuumGluing

/-!
Pairing the rear boundary with the diagonal constructs the binding of the four-holed page.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Pages.Cuffs
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing PlanarCurves Manifold.Collars.InteriorCuts Skein.SeamAction PageResolution
open AnnularWords Annulus.SimpleObjects CuffActions
open OAI.CategoryTheory.BigradedDG.Morita.Pointed PageEstimates
  OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {n : ℕ}

section
variable {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws} {a : CylinderOps}
  {k : AnnularModelAt R a models .lifted} {T : ThreeEnds n} {L : PageSummands H R n}

def binding (g : CuffSimples T F P k L) (b : DiagonalSplitting L.page) :
    L.page.CornerData where
  source := cuffCategory H R .lifted
  unit := vacuum H R .lifted
  Label := TripleWeight .lifted
  simple := cuffSimple F k
  positiveSimples := g.lines
  diagonalZero_unit := g.vacuum_bound
  functor := phasedInsertion T F P
  homGap := g.insertion_gap
  maps_simples := g.powers
  maps_unit := g.empty

  corner := b.B
  pair := b.pair
  diagonal := b.diag
  restrictDiagonal_equiv := b.split

end

abbrev easternLabel (R : PhasedCategories) (T : ThreeEnds n) (i : MulticurveLabel n) :
    eastBoundary R T.eastPage :=
  chamberInclusion R (M := PlanarCurves.slab n) (.refl _) (generatorWire i)

variable (T : ThreeEnds n)

def RealizesJointPairing {L : PageSummands H R n} (c : Gluing) (b : DiagonalSplitting L.page) :
    Prop :=
  ∃ (U : BoundaryPiece threeAnnuli) (S : Cutting U T.eastPage),
    RealizesPairing b (pairingFunctor R c S) (easternLabel R T)

variable (L : PageSummands H R n)

def entrance :
    EnhancedSewing.Corner.PieceLabels R .lifted T.eastPage.cell (sourceCategory L.page) where
  inclusion := toChamber L.page (M := T.eastPage.chamber) (.refl _)
  obj := easternLabel R T
  inclusion_obj := toChamber_sends L.page (M := T.eastPage.chamber) (.refl _)
  obj_vacuum := toChamber_vac L.page (M := T.eastPage.chamber) (.refl _)

lemma entrance_morita (r : CompressionFullyFaithful R) :
    (entrance T L).inclusion.IsMoritaEquivalence :=
  toChamber_morita L.page (M := T.eastPage.chamber) (.refl _) L.base r (.refl _) rfl

variable {T L}
variable (r : CompressionFullyFaithful R)
variable (c : Gluing) (S : Cutting T.eastPage T.eastPage)

abbrev diagonalSewing := EnhancedSewing.Corner.Presentation c S.split (entrance T L) (entrance T L)

variable {c}
variable (q : diagonalSewing (L := L) c S) (D : DoubleModule R c S.split .lifted)

section Spine
variable (a : Page H R)

def diagonalPairing {b : Manifold.Gluing.OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
    {M : Manifold.Collars.OrientedBody b} {c : Gluing}
    {s : Manifold.Collars.OrientedCut Y M.neg M} {P : EnhancedSewing.Corner.PieceLabels R .lifted M
        (sourceCategory a)} (q : EnhancedSewing.Corner.Presentation c s P P)
    (p : P.inclusion.FullyFaithful) (D : DoubleModule R c s .lifted) : DiagonalSplitting a :=
  ⟨q.category, q.pairing, q.diagonal D, q.split_diagonal p D⟩

end Spine

def pairingOfSewing : DiagonalSplitting L.page :=
  diagonalPairing L.page q (entrance_morita T L r).fullyFaithful D

lemma pairingOfSewing_realizes : RealizesJointPairing T c (pairingOfSewing r S q D) :=
  ⟨_, S,
    (entrance T L).oppositeInclusion,
    (entrance T L).inclusion,
    q.inclusion,
    (entrance T L).oppositeInclusion_morita (entrance_morita T L r),
    entrance_morita T L r,
    (entrance T L).inclusion_obj,
    q.fullyFaithful,
    q.pairing_comp_inclusion⟩

end Pages.Cuffs

end

end OAI.Geometry.ExoticSphere
