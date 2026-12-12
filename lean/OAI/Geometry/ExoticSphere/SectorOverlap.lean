import OAI.Geometry.ExoticSphere.CapEvaluation
import OAI.Geometry.Skein.SectorPairing

/-!
For interlacing arcs, evaluating the localized pair of sector readings gives the same ball label as
sewing the sectors.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section
namespace SectorOverlap
open Skein Skein.CoreLoop Skein.SeparatingCut Skein.SeparatingCut.Reparametrization
  Skein.DiskReading Skein.CoreLoop.ClosedEvaluation
open CapEvaluation Skein.Tube.Filling
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.SeparatingCut.Straightening

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U V Z W : Arc}
  {P : PhasedBoundaryLink R}

structure Interlaces (U V : Arc) : Prop where
  starts_before : U.lo < V.lo
  overlaps : V.lo < U.hi
  ends_before : U.hi < V.hi
  ends_before_wrap : V.hi < U.complement.hi

end SectorOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section
namespace SectorOverlap
open Skein Skein.CoreLoop Skein.SeparatingCut Skein.SeparatingCut.Reparametrization
  Skein.DiskReading Skein.CoreLoop.ClosedEvaluation
open CapEvaluation
open SectorClosure (semicircle pairedProfile semicircle_endpoints)
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.SeparatingCut.Straightening

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U V Z W : Arc}
  {P : PhasedBoundaryLink R}
variable {J : Band}
open Skein.Tube.Filling

section
variable {a : Meridian.closedRegion T R ⊆ S.gap J.lo J.hi}

lemma extend_eq_include (j : Region.PhasedFilling (tubeRegion T R h)) :
    extendByEmpty j.underlying = extendToAmbient J a j := by
  apply Region.Filling.ext
  · rw [extendByEmpty_slots, extendToAmbient_slots]
  apply FramedSubmanifold.ext_frame; funext x; by_cases t : x ∈ closedRegion T R
  · exact (extendByEmpty_on j.underlying t).self_of_nhds.trans
      (extendToAmbient_agrees J a j x t).symm
  exact (extendByEmpty_off j.underlying (mt (fun y => openRegion_subset T R y)
        t)).self_of_nhds.trans (extendToAmbient_off J a j x t).symm

variable (B : PairEnclosure (T := T) (h := h) P U J a (V.closedSector T R))
variable (F : Region.PhasedFilling (U.complement.phasedSector T h P P))
  (G : Region.PhasedFilling (U.phasedSector T h P P))

def toSectorPair (I : PairEnclosure.LocalizedPair (K := V.closedSector T R) F G) :
    SectorMoves F.underlying G.underlying B :=
  ⟨I.firstMotion, I.first_supported, I.secondMotion, I.second_supported, I.first_localized,
      I.second_localized⟩

lemma innerEvaluation_eq_sectorEvaluation (s : Interlaces U V) (x : EvaluationLaws S.ballData)
    (i : PairEnclosure.LocalizedPair (K := V.closedSector T R) F G) :
    i.innerEvaluation F G B = sectorEvaluation F.underlying G.underlying B := by
  let u := toSectorPair B F G i
  rw [← Tube.SectorPairing.value_eq_sectorEvaluation B s.starts_before s.overlaps s.ends_before
      s.ends_before_wrap x _ _ u]
  let P1 := i.closedDiagram (w := a) F G
  have j : u.closure F.underlying G.underlying B = P1 :=
    extend_eq_include (a := a) (closePair P U (i.moveFirst F G) (i.moveSecond F G))
  have l : u.movedClosure F.underlying G.underlying B = P1.push B.motion B.isotopic.within :=
    congrArg (fun b => Filling.push b B.motion B.isotopic.within) j
  suffices ∀ A :
      Region.Filling (ClosedEvaluation.fullSlice S).piece, ∀ t :
        BallSplitting.Substitution.BallCut A [] A.slots B.ball B.link, A =
        P1.push B.motion B.isotopic.within → i.innerEvaluation F G B =
        t.innerFilling.list.evaluation from this _ (u.diagram _ _ _) l
  rintro _ t rfl; rfl

end

open CapEvaluation.DegreeZero
variable {f : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
  {D : PhasedBoundaryLink Tube.tubeRadius}
    (B : EvaluationBall T J f D) (e : EulerShift.HasEulerShift S.ballData)
variable (N : SectorDrawing T D semicircle.complement) (L : SectorDrawing T D semicircle)

lemma semicircle_interlaces : Interlaces semicircle SectorClosure.Degree.sectorAroundPi := by
  let U := SectorClosure.Degree.sectorAroundPi
  constructor
  all_goals first| rw [semicircle_endpoints.1]| rw[semicircle_endpoints.2]| rw[Arc.complement]
  · change 0 < π-1; linarith [Real.pi_gt_three]
  · change π-1 < π; linarith [Real.pi_gt_three]
  · change π < π+1; linarith [Real.pi_gt_three]
  change π+1 < semicircle.lo + 2*π; rw [semicircle_endpoints.1]; linarith [Real.pi_gt_three]

end SectorOverlap

end

end OAI.Geometry.ExoticSphere
