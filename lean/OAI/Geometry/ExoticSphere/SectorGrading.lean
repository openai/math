import OAI.Geometry.Skein.CoreLoop

/-!
The degree of a closed filling obtained from two sectors is the sum of their degrees.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section
namespace SectorClosure
open Skein Skein.SeparatingCut Skein.DiskReading Skein.Sector.Meridian.Transport
open ParallelCore Skein.Sector Skein.SeparatingCut.Reparametrization
  Skein.Sector.Meridian.Transport.Bidegree Skein.Sector.Meridian.Transport.CorePair

open Skein.EulerShift
variable {H : BallOperations} (id0 : Reparametrization.PreservesIdentity H) (A : DottedTheory H)

namespace Degree
open Skein.Sector.Meridian Skein.Sector.Region

-- General results before cap restrictions.
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
    (P : AxisChart) (q : P.PreservesOrientation T) (p : EvaluationLaws S.ballData)
      (d : DotAction S.ballData) (s : FiberModels S.ballData d) (t : P.Planar) (w : d.SlideLaws)
variable (u : OppositeFramings.outRadius < R)
variable (a : Arc) (e : HasEulerShift S.ballData)
variable (K : Type) [Field K] [_root_.Algebra ℂ K] [CharZero K]

include s e

include w

omit s w

lemma closure_degree (J : Band) (v : closedRegion T R ⊆ S.gap J.lo J.hi) (D : PhasedBoundaryLink R)
    (F : Region.PhasedFilling (a.complement.phasedSector T h D D)) (G : Region.PhasedFilling
        (a.phasedSector T h D D)) :
    CapBoundary.close (S := S) J (insertIntoSlab J v (h := h)
        ((a.completes_complement.phasedGluing T h D D).sew F.cls G.cls)) ∈
      (Retiming.eulerGrading e).ordinaryGrading.component
      (bidegree F.underlying+bidegree G.underlying) := by
  let s := (a.completes_complement.phasedGluing T h D D); let W := SlabInsertion.insertInSlab T h J v (s.gluePhasedFilling F G); let A := (ambientSlab S J).phasedRepresentative W
  let V := ((J.above S).glue A).glue (J.below S)
  let P := Retiming.eulerGrading e
  rw [Gluing.sew_cls, SlabInsertion.insertInSlab_cls]; apply (P.ordinaryGrading_mem).mpr; erw [CapBoundary.close_apply]
  have k : V.rep.cls ∈ (P.grading S.lo S.hi).component (P.deg V.rep) := P.cls_mem V.rep
  have j : P.deg V.rep = bidegree F.underlying+bidegree G.underlying := by
    change P.deg (((J.above S).rep.glue A.rep).glue (J.below S).rep) = _
    erw [P.deg_glue, P.deg_glue, show P.deg (J.above S).rep = 0 from vacuum_deg ..,
        show P.deg (J.below S).rep = 0 from vacuum_deg .., add_zero, zero_add]
    unfold A; erw [SlabInsertion.degree_eq_bidegree]; exact (SlabInsertion.bidegree_insertInSlab T h J v _).trans (SlabInsertion.bidegree_glue T h D a F G)
  rw [j] at k; exact k

end Degree
end SectorClosure

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section
namespace SectorClosure.Degree
open Skein.Sector

def sectorAroundPi : Meridian.Arc := ⟨π-1, π+1, by linarith, by linarith [Real.two_le_pi]⟩

end SectorClosure.Degree

end

end OAI.Geometry.ExoticSphere
