import OAI.Geometry.ExoticSphere.SectorPhase
import OAI.Geometry.Skein.LeeField

/-!
Two pairs of sector readings with basis labels represent the marked torus and twice the vacuum in
the cap.
-/

namespace OAI.Geometry.ExoticSphere

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Manifold _root_.Topology Function Real DirectSum
open Skein Skein.SeparatingCut Skein.DiskReading Skein.CoreLoop Skein.BallSplitting.Substitution
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure
noncomputable section
namespace MarkedSectors

variable {S : Ambient} {A : Region S} {T : FramedTube S.X} {J : Band}
variable {w : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
  {P : PhasedBoundaryLink Tube.tubeRadius}

/-- One marked or blank input couple, with the actual lift and the **specific** compression
moves (and all parameter records). -/
@[ext]
structure DegreeZeroPair (T : FramedTube S.X) (P : PhasedBoundaryLink Tube.tubeRadius) where
  complementReading : SectorDrawing T P semicircle.complement
  semicircleReading : SectorDrawing T P semicircle
  localization : LocalizedPair (T := T) (K := sectorWall T) complementReading semicircleReading
  degree_zero : totalDegree T complementReading semicircleReading = 0

namespace DegreeZeroPair
variable (B : EvaluationBall T J w P) (sc : EvaluationLaws S.ballData) (v : DegreeZeroPair T P)

def evaluations : Label B × CapModule T :=
  (evaluate v.complementReading v.semicircleReading B v.localization,
      composeSectors T P v.complementReading.cls v.semicircleReading.cls)

end DegreeZeroPair

-- For each rim (and each bidegree independently) allow any given basis of actual homogeneous
-- labels.
variable (g : ∀ L j, Set (S.ballData.Label L j))
variable (lifts : ∀ L j, Submodule.span ℂ (g L j)=⊤)
variable (B : EvaluationBall T J w P) (sc : EvaluationLaws S.ballData)

def LabelsIn (l : List (SeparatingCut.Slot S)) := ∀ s ∈ l, s.label ∈ g s.link s.deg

def PairLabelsIn (v : DegreeZeroPair T P) :=
  LabelsIn g v.complementReading.underlying.slots ∧ LabelsIn g v.semicircleReading.underlying.slots

end MarkedSectors

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Manifold _root_.Topology Function Real DirectSum BigOperators
open Skein Skein.SeparatingCut Skein.DiskReading Skein.CoreLoop Skein.BallSplitting.Substitution
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure Skein
noncomputable section
namespace MarkedSectors

variable {S : Ambient} {T : FramedTube S.X} {J : Band}
variable {w : Meridian.closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
  {P : PhasedBoundaryLink Tube.tubeRadius}
variable (B : EvaluationBall T J w P)
open Skein.Isotopy DegreeZeroPair

variable (g : ∀ L j, Set (S.ballData.Label L j))

abbrev RestrictedPair (T : FramedTube S.X) (P : PhasedBoundaryLink Tube.tubeRadius) :=
  { t : DegreeZeroPair T P // PairLabelsIn g t }

end MarkedSectors

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function Set Filter Manifold.PartialDiffeomorph Finsupp
open scoped ContDiff _root_.Manifold _root_.Topology Function DirectSum BigOperators Cap
open Skein Skein.SeparatingCut Skein.DiskReading Skein.CoreLoop Skein.BallSplitting.Substitution
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (pairedProfile emptyProfile semicircle)
open ApertureAlgebra Skein.AnnularTrace WesternCollar
open ClosedSkein
open Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure
open Skein
open Skein.CoefficientAction (leeField)
noncomputable section
namespace MarkedSectors.BasisLabeling
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

local notation "T₁" => InsetTube.markedTube

local notation "S₁" => ClosedSkein.region

abbrev BasisPair := RestrictedPair (S := S₁) Skein.CoefficientAction.FixedLabels.basisLabels T₁ pairedProfile

end MarkedSectors.BasisLabeling

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function Set Filter Manifold.PartialDiffeomorph Finsupp
open scoped ContDiff _root_.Manifold _root_.Topology Function DirectSum BigOperators Cap
open Skein Skein.SeparatingCut Skein.DiskReading Skein.CoreLoop Skein.BallSplitting.Substitution
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (pairedProfile emptyProfile semicircle)
open ApertureAlgebra Skein.AnnularTrace WesternCollar
open ClosedSkein
open Skein.CoreLoop.ClosedEvaluation Skein.CoreLoop.ClosedEvaluation.PairEnclosure Skein
  ClosedSkein.Sectors SectorPhase
open Skein.CoefficientAction (leeField)
noncomputable section
namespace MarkedSectors
section
variable {S : Ambient}

private lemma labelsIn_of_empty {E : Region S} (A : Region.Filling E) (p : A.slots=[]) (g) :
    LabelsIn (S := S) g A.slots := by
  intro i h; rw [p] at h; cases h

end
namespace BasisLabeling.Generators
open DegreeZeroPair
local notation "pt" => BasisLabeling.BasisPair
local notation "S'" => ClosedSkein.region
local notation "T" => InsetTube.markedTube
local notation "B" => Torus.markedCut
local notation "V" => DegreeZeroPair (S:=S') T pairedProfile

private abbrev complementIdentity :=
  (pairedProfile.sectorId (S := S') T Tube.tubeRadius_lt_one semicircle.complement)

private abbrev semicircleIdentity :=
  (pairedProfile.sectorId (S := S') T Tube.tubeRadius_lt_one semicircle)

def torus : pt := by
  let i :=
    Classical.choice (PairEnclosure.exists_localizedPair complementIdentity semicircleIdentity B)
  let t : V :=
    ⟨complementIdentity, semicircleIdentity, i, (Tube.Filling.degree_closedProfile
          (S := S') T Tube.tubeRadius_lt_one semicircle pairedProfile).trans
        (Tube.Filling.degree_pair (S := S') T Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one
          (Khovanov.DiagramOperations.hasEulerShift Khovanov.SignedOperations.movieData))⟩
  exact ⟨t, labelsIn_of_empty (t.complementReading.underlying) rfl _,
      labelsIn_of_empty (t.semicircleReading.underlying) rfl _⟩

def doubleVacuum : pt := by
  let i := Classical.choice (PairEnclosure.exists_localizedPair turnbackLift markedLift B)
  let t : V := ⟨turnbackLift, markedLift, i, turnback_closure_eval.1⟩
  refine ⟨t, labelsIn_of_empty turnbackLift.underlying ?_ _,
      labelsIn_of_empty markedLift.underlying rfl _⟩
  rw [turnbackLift_filling]; rfl

lemma cap_torus : (evaluations B torus.val).2 = pairedClass (S := S') T :=
  pairedProfile.sew_identity T Tube.tubeRadius_lt_one (S := S') semicircle.completes_complement

lemma cap_doubleVacuum : (evaluations B doubleVacuum.val).2 = (2 : ℂ) • emptyClass (S := S') T :=
  turnback_closure_eval.2.1

end BasisLabeling.Generators
end MarkedSectors

end

end OAI.Geometry.ExoticSphere
