import OAI.Geometry.Skein.SignedDisk.Generators.PlanarMatchings
import OAI.Geometry.Skein.SignedDisk.TangleCategory.ElementaryCrossings
import OAI.Geometry.Skein.SignedDisk.Writhe.Splicing

/-!
With alternating boundary directions, every matching has a tangle representative.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

variable {r s : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
  {V : TangleAction K T webSector}

lemma realize_uniform_web [FramingLaws] (G : FramingComparison V)
    (w : BoundaryWeb r.orderedDiagram.boundary s.orderedDiagram.boundary)
    (h : CircleFree w) (t : AdmitsOrientation _ _ w) :
    ∃ a : DiskTangle r s, (webSector.field r s).Isomorphic (V.obj a) (webObject .special w) := by
  obtain ⟨X, b, d⟩ := OrderedStrands.draw _ _ w h t
  obtain ⟨a, rfl⟩ := tangleEquiv.surjective X
  have z :=
    (tangleEquiv a).hasBlackboardEnds.framingIndex_zero (fun p m => (b.blackboard p m).1)
      b.injectiveProjection.1
  have g : (webSector.field r s).ShiftedIso (reducedTangle (tangleEquiv a)) (V.obj a) 0 := by
    simpa only [z, neg_zero] using! G.tangleShift a
  obtain ⟨j⟩ := (planar _ b.injectiveProjection).2 w d
  exact ⟨a, ⟨(g.iso.symm.trans (reduceIso j)).trans (CategoryTheory.TwistedComplex.componentIso
          reduceBase w).iso.symm⟩⟩

lemma realize_uniform_matching [FramingLaws] (G : FramingComparison V)
    {b : Bool} (l : ConstantBoundaryColor b r.orderedDiagram.boundary)
      (k : ConstantBoundaryColor b s.orderedDiagram.boundary)
    (x : PlanarMatching r.boundaryList s.boundaryList) :
    ∃ a : DiskTangle r s, (webSector.field r s).Isomorphic (V.obj a) (webSectors.zero.matching x) :=
  realize_uniform_web G (toMatching x).web (toMatching x).circleFree (l.admitsOrientation k _)

lemma constantBoundaryColor_keys (r : OrderedConfig) (b : Bool)
    (h : ∀ (i : ℕ) (e : i < r.boundaryList.length), r.boundaryList[i] = SignedPoint.single
        (changeShade i b)) :
    ConstantBoundaryColor b r.orderedDiagram.boundary := by
  rw [constantBoundaryColor_iff]
  intro i
  change ∀ (i : ℕ) (_ : i < (List.ofFn (SignedPoint.single ∘
          r.orderedDiagram.boundary.directions)).length),
    (List.ofFn (SignedPoint.single ∘ r.orderedDiagram.boundary.directions))[i] = SignedPoint.single (changeShade i b) at h
  simpa using h i.val (by simp)

end

end OAI.Geometry.Skein.SignedDisk.Generators
