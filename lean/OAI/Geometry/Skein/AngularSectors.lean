import OAI.Geometry.Skein.AnnularTrace
import OAI.Geometry.Skein.Sector.PairedSupertrace

/-!
A framed tube carries angular sectors with prescribed boundary profiles. The comparison data relate
sector gluing to annular closure.
-/

namespace OAI.Geometry.Skein.AnnularTrace

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Sector
open Skein SeparatingCut OAI.Algebra.BigradedComplex

namespace Tube
open Sector.Region Sector.Region.Filling Sector.Meridian Sector.Meridian.BoundaryLink
open scoped Sector.Meridian.Arc

def radius : ℝ := 9/10

lemma radius_lt_one : radius < 1 := by norm_num [radius]

lemma outerRadius_lt_radius : OppositeFramings.outRadius < radius := by
  norm_num [radius, OppositeFramings.outRadius]

abbrev BoundaryProfile := BoundaryLink radius

variable {W : Ambient} (T : FramedTube W.X)

/-- The solid torus link (unlifted) in a meridional section. -/
def forgetPhase (E : PhasedBoundaryLink radius) : BoundaryProfile :=
  ⟨E.link, E.support_subset, E.closed⟩

abbrev empty : BoundaryProfile := forgetPhase (PhasedBoundaryLink.empty _)

abbrev marked : BoundaryProfile := forgetPhase (PhasedBoundaryLink.cores outerRadius_lt_radius)

def single (s : Bool) : BoundaryProfile :=
  { link := PhasedBoundaryLink.orientedCore s
    support_subset := fun x v =>
      Metric.mem_ball.mpr (by
        change dist x.2 0 < radius
        rw [dist_zero_right, (PhasedBoundaryLink.mem_orientedCore _ _).1 v, PhasedBoundaryLink.locus, parallelPoint_norm]; norm_num [radius])
    closed := PhasedBoundaryLink.closed_core s }

abbrev region := Meridian.closedRegion (S := W) T radius

abbrev zone := Meridian.tubeRegion (S := W) T radius radius_lt_one

open Sector.Meridian.BoundaryLink in

/-- The literal angular sector identity (no ball labels), unlifted. -/
def identity (E : BoundaryProfile) (u : Arc) : Region.Filling (sector T radius_lt_one u E E) where
  slots := []
  sheet := E.torusSheet T
  apart := List.Pairwise.nil
  bodies := by simp
  matchSlots := by simp
  bound := by
    rw [holes_nil, sdiff_empty]; exact (E.compact_torusSheet radius_lt_one).inter_right (sector T radius_lt_one u E E).closed
  collar x p := by
    by_cases k : x ∈ Meridian.openRegion T radius
    · rcases Meridian.boundary_subset_meridians radius_lt_one p k with d|d
      · rw [BoundaryLink.frame_left T radius_lt_one u E E d.2]
      · rw [BoundaryLink.frame_right T radius_lt_one u E E d.2]
    exact (E.frame_vanishes radius_lt_one k).trans (BoundaryLink.boundaryFrame_vanishes T
        radius_lt_one u E E k).symm

open Sector.Meridian.BoundaryLink in
def cylinder (E : BoundaryProfile) : Region.Filling (zone T) where
  slots := []
  sheet := E.torusSheet T
  apart := List.Pairwise.nil
  bodies := by simp
  matchSlots := by simp
  bound := by
    rw [holes_nil, sdiff_empty]; exact (E.compact_torusSheet radius_lt_one).inter_right (zone T).closed
  collar x y := E.frame_vanishes radius_lt_one y.2

lemma cylinder_marked_sheet (F : IndexedFilling W) (b : SeparatingCut.ParallelTori F T) :
    (cylinder T marked).sheet = (record F).sheet := PhasedBoundaryLink.torusSheet_cores T
      outerRadius_lt_radius b

lemma forgetPhase_closure (F : PhasedBoundaryLink radius) :
    Region.PhasedModule.forget _ (F.closure (S:=W) T radius_lt_one).cls=(cylinder T (forgetPhase F)).cls := by rw [Region.PhasedModule.forget_cls]; rfl

open GL2Word hiding trivial
variable {T}

def strand (forward s : Bool) : GL2Word := if s = forward then GL2Word.standard else dual

structure Comparison {P : CoreRepresentation} (A : AnnularClosure P) (L : LiftedClosure A)
    {W : Ambient}
    (T : FramedTube W.X) (forward : Bool) where
  obj : BoundaryProfile → P.category.Obj
  emptyIso : P.category.IsoZero (obj empty) (P.obj .trivial)
  strandIso (s) : P.category.IsoZero (obj (single s)) (P.obj (Tube.strand forward s))
  pairIso : P.category.IsoZero (obj marked) (P.obj standardDual)
  sector (u : Arc) (E D : BoundaryProfile) : Filling.SkeinModule (BoundaryLink.sector T radius_lt_one u E D) →ₗ[ℂ] P.category.HomCohomology (obj E) (obj D)
  sector_id u E : sector u E E (identity T E u).cls = (P.category.homComplex (obj E) (obj E)).cx.includeDegree 0 (P.category.idZero (obj E))
  evaluate : Filling.SkeinModule (zone T) →ₗ[ℂ] A.endAlgebra.differentialAlgebra.CohomologyRing
  evaluate_sector_glue (E D : BoundaryProfile) (u : Arc) (x y) :
    evaluate ((u.completes_complement.gluing (E := E) (D := D) radius_lt_one).sewUnphased x y) =
      A.close (obj E) (P.category.compCohomology (obj E) (obj D) (obj E) (sector u.complement D E x) (sector u E D y))
  evaluateLifted : Region.PhasedModule (zone T) →ₗ[ℂ] L.endAlgebra.differentialAlgebra.CohomologyRing
  forget_evaluate (x) : (L.cover.forgetAlgebraHom 0).cohomologyHom (evaluateLifted x) = evaluate (Region.PhasedModule.forget _ x)
  sector_mem u E D (x) : sector u E D (Filling.cls x) ∈
    (P.category.homComplex (obj E) (obj D)).cx.cohomologyGrading.component (Transport.Bidegree.bidegree x)
  evaluate_mem (x) : evaluate (Filling.cls x) ∈ A.endAlgebra.differentialAlgebra.ringGrading.component (Transport.Bidegree.bidegree x)
  evaluateLifted_mem (x) : evaluateLifted (Region.PhasedFilling.cls x) ∈ L.endAlgebra.differentialAlgebra.ringGrading.component (Transport.Bidegree.bidegree x.underlying)

end Tube

end

end OAI.Geometry.Skein.AnnularTrace
