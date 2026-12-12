import OAI.Geometry.ExoticSphere.WesternMarkedTube

/-!
The parallel pair at the chosen cap depths and the marked tube define the same class in the closed
skein module.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function
open _root_.Topology Set Filter Function _root_.Manifold Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut
open ExoticSphere Manifold.Gluing
open Cap WesternCollar
noncomputable section

namespace MarkedPair

abbrev linkTheory : Khovanov.DiagramChoice := Khovanov.Diagram.chooseDiagram

variable (G : linkTheory.BallOperations)

abbrev ballData : BallOperations := linkTheory.labels G

abbrev cut : Ambient := WesternCollar.cut Orientation.induced (linkTheory.preservesIdentity G)

section Literal

open Skein.Isotopy _root_.OAI.Geometry.ExoticSphere.Lattice
open CapChart
open OAI.Algebra.BigradedComplex

abbrev ParallelPair : Type := ParallelTori.FramedPair chart

def depths (i : Bool) : Half := if i then ⟨1/8, by norm_num⟩ else ⟨1/16, by norm_num⟩

theorem depths_ne : depths false ≠ depths true := by
  intro h; have : (1/16 : ℝ) = 1/8 := congrArg Subtype.val h
  norm_num at this

def pair : ParallelPair := Edge25.framedPair MarkedTube.centralParameter depths depths_ne

structure ProductPair (p : ParallelPair) : Prop where
  in_disk : ParallelTori.CentersIn normalDisc p
  minus : (p.slice false).frame.toContinuousLinearMap.det < 0
  plus : 0 < (p.slice true).frame.toContinuousLinearMap.det

theorem literal_pair : ProductPair pair where
  in_disk i := Edge25.pushOff_mem_disc ..
  minus := basisOn_det
  plus := by
    change 0 < (basisOn true).toContinuousLinearMap.det
    rw [show (basisOn true).toContinuousLinearMap.det = 1 from
      LinearMap.det_id (M := Skein.Euclidean 2) (A := ℝ)]; norm_num

end Literal

abbrev filling (p : ParallelPair) :=
  CompactSheet.toFilling Orientation.induced (ballData G) p.sheet p.isCompact_support

abbrev capFilling : Filling Orientation.induced (ballData G) := filling G pair

abbrev tubeFilling : IndexedFilling (MarkedPair.cut G) :=
  MarkedTube.markedFilling Orientation.induced (linkTheory.preservesIdentity G)

theorem cap_class_eq_tube : LasagnaModule.mk (capFilling G) = LasagnaModule.mk (tubeFilling G) :=
  MarkedTube.cap_class_eq_marked ..

end MarkedPair

end

end OAI.Geometry.ExoticSphere
