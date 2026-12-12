import OAI.Geometry.ExoticSphere.SlotFraming

/-!
Inclusions of regions extend fillings by the empty filling. Slot comparisons relate the annular
evaluations at the two ends by quasi-isomorphisms compatible with forgetting the phase.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace Manifold.PartialDiffeomorph
  _root_.Manifold
open ExoticSphere CapGluing
open Skein Cap ParallelCore Skein.Sector
open OAI.Algebra.BigradedComplex

namespace SlotFraming.PieceInclusion

open Skein.Sector.Region
variable {S : SeparatingCut.Ambient}
variable {A B D : Region S}

structure Inclusion (A B : Region S) : Prop where
  source_empty : A.TrivialBoundary
  target_empty : B.TrivialBoundary
  carrier_subset : A.carrier ⊆ B.carrier
  free_subset : A.freeRegion ⊆ B.freeRegion

namespace Inclusion
variable (h : Inclusion A B) (t : Inclusion B D)

include h t in
protected theorem comp : Inclusion A D :=
  ⟨h.source_empty, t.target_empty, h.carrier_subset.trans t.carrier_subset,
      h.free_subset.trans t.free_subset⟩

protected theorem of_interior (i : A.TrivialBoundary) (j : B.TrivialBoundary)
    (v : A.carrier ⊆ B.freeRegion) :
    Inclusion A B :=
  ⟨i, j, v.trans B.freeRegion_subset, A.freeRegion_subset.trans v⟩

include h in
open Classical in
lemma gluing : Gluing A (B.complement A) B where
  cover := Set.Subset.antisymm (fun x hx => if p : x ∈ A.freeRegion then Or.inl (A.freeRegion_subset p) else Or.inr ⟨hx, p⟩) (union_subset h.carrier_subset sdiff_subset)
  left_free_subset := h.free_subset
  right_free_subset := sdiff_subset
  overlap_left := fun _ p => ⟨p.1, p.2.2⟩
  overlap_right := fun _ p => ⟨p.2, fun t => t.2 p.1⟩
  overlap_frame := fun x p => h.source_empty.frame x ⟨p.1, p.2.2⟩
  overlap_phase := fun x p => h.source_empty.color x ⟨p.1, p.2.2⟩
  boundary_frame x := ⟨fun p => (h.target_empty.frame x p.1).trans (h.source_empty.frame x ⟨p.2, fun t => p.1.2 (h.free_subset t)⟩).symm, fun p => h.target_empty.frame x p.1⟩
  boundary_phase x := ⟨fun p => (h.target_empty.color x p.1).trans (h.source_empty.color x ⟨p.2, fun t => p.1.2 (h.free_subset t)⟩).symm, fun p => h.target_empty.color x p.1⟩

abbrev empty := Region.TrivialBoundary.empty (P := B.complement A) .idle

abbrev includePhased := h.gluing.sew.flip (Region.PhasedFilling.cls (empty (A := A) (B := B)))

abbrev includeUnphased :=
  h.gluing.sewUnphased.flip (Region.Filling.cls (empty (A := A) (B := B)).underlying)

abbrev extendFilling (x : PhasedFilling A) : PhasedFilling B :=
  h.gluing.gluePhasedFilling x (empty (A := A) (B := B))

@[simp] lemma includePhased_class (x : PhasedFilling A) :
    h.includePhased x.cls = (h.extendFilling x).cls :=
  h.gluing.sew_cls x (empty (A := A) (B := B))

@[simp] lemma includeUnphased_class (x : Region.Filling A) :
    h.includeUnphased x.cls = (h.gluing.glueFilling x (empty (B := B)).underlying).cls :=
  h.gluing.sewUnphased_cls x (empty (A := A) (B := B)).underlying

lemma includePhased_comp (x) :
    t.includePhased (h.includePhased x) = (h.comp t).includePhased x := by
  let Q := empty (A := B) (B := D); let W := empty (A := A) (B := B); let R := empty (A := A) (B := D)
  have v (x : PhasedFilling A) :
      t.includePhased (h.includePhased x.cls) = (h.comp t).includePhased x.cls := by
    rw [includePhased_class, includePhased_class, includePhased_class]
    have agree (y : S.X) (p : y ∈ D.carrier) :
        (t.extendFilling (h.extendFilling x)).frame y = ((h.comp t).extendFilling x).frame y ∧
          (t.extendFilling (h.extendFilling x)).phaseFn y = ((h.comp t).extendFilling x).phaseFn
          y := by
      by_cases j : y ∈ A.carrier
      · refine ⟨((t.gluing.glueFilling_left (h.extendFilling x).underlying Q.underlying y
                (h.carrier_subset j)).self_of_nhds).trans
          (((h.gluing.glueFilling_left x.underlying W.underlying y j).self_of_nhds).trans (((h.comp t).gluing.glueFilling_left x.underlying R.underlying y j).self_of_nhds).symm),
          ((t.gluing.gluePhasedFilling_left _ Q y (h.carrier_subset j)).self_of_nhds).trans (((h.gluing.gluePhasedFilling_left x W y j).self_of_nhds).trans (((h.comp t).gluing.gluePhasedFilling_left x R y j).self_of_nhds).symm)⟩
      have w : y ∈ (D.complement A).carrier := ⟨p, fun i => j (A.freeRegion_subset i)⟩
      have v :
          (t.extendFilling (h.extendFilling x)).frame y = 0 ∧
            (t.extendFilling (h.extendFilling x)).phaseFn y = 1 := by
        by_cases u : y ∈ B.carrier
        · let e : y ∈ (B.complement A).carrier := ⟨u, w.2⟩
          refine ⟨((t.gluing.glueFilling_left (h.extendFilling x).underlying Q.underlying y
                  u).self_of_nhds).trans ((h.gluing.glueFilling_right x.underlying W.underlying y
                  e).self_of_nhds), ((t.gluing.gluePhasedFilling_left _ Q y u).self_of_nhds).trans
              ((h.gluing.gluePhasedFilling_right x W y e).self_of_nhds)⟩
        let v : y ∈ (D.complement B).carrier := ⟨p, fun i => u (B.freeRegion_subset i)⟩
        exact ⟨(t.gluing.glueFilling_right _ Q.underlying y v).self_of_nhds,
            (t.gluing.gluePhasedFilling_right _ Q y v).self_of_nhds⟩
      exact ⟨v.1.trans (((h.comp t).gluing.glueFilling_right _ R.underlying y w).self_of_nhds).symm,
          v.2.trans (((h.comp t).gluing.gluePhasedFilling_right _ R y w).self_of_nhds).symm⟩
    apply (PhasedFilling.respects _).reparametrization (F := t.extendFilling (h.extendFilling x))
      (G := (h.comp t).extendFilling x)
    · refine .of_agree ?_ (fun _ p => (agree _ p).1)
      change _++([])++([]) = (_ : List _)++[]; rw [List.append_nil]
    exact fun _ p => (agree _ p.1).2
  exact DFunLike.congr_fun (Region.PhasedModule.linear_ext
      (u := t.includePhased.comp h.includePhased) (v := (h.comp t).includePhased) v) x

lemma forget_includePhased (x) :
    Region.PhasedModule.forget B (h.includePhased x) = h.includeUnphased
      (Region.PhasedModule.forget _ x) := by
  dsimp only [includePhased, includeUnphased, LinearMap.flip_apply]; rw [h.gluing.sew_forget, Region.PhasedModule.forget_cls]

end Inclusion

open WesternCollar
open Skein.AnnularTrace.Tube
variable {H : BallOperations} (e : Reparametrization.PreservesIdentity H)
open _root_.OAI.Geometry.ExoticSphere.WesternCollar.Orientation (induced)

abbrev cut := WesternCollar.cut induced e

abbrev outerBand := Meridian.ambientSlab (PieceInclusion.cut e) InsetTube.band

theorem slotInclusion (k : Incidence.Corridor) :
    Inclusion (SlotChart.emptyPiece induced e k) (outerBand e).piece :=
  ⟨SlotChart.emptyPiece_nil _ _ _, Meridian.trivialBoundary_ambientSlab _ _,
      SlotChart.carrier_subset_slab _ _ _, SlotChart.free_subset_gap ..⟩

variable {e}

abbrev intoBand (A : Region (WesternCollar.cut induced e)) (v : Inclusion A (outerBand e).piece) :=
  (outerBand e).enter.comp v.includePhased

end SlotFraming.PieceInclusion

end

end OAI.Geometry.ExoticSphere

/-! ## Supplying the local comparisons -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped _root_.Manifold _root_.Topology Function
open Set Filter Function Manifold.PartialDiffeomorph
open ExoticSphere CapGluing Cap
open Skein ParallelCore Skein.Sector
open WesternCollar
open OAI.Algebra.BigradedComplex

namespace SlotFraming.PieceInclusion

open Skein.Sector.Region
open _root_.OAI.Geometry.ExoticSphere.WesternCollar.Orientation (induced)
open Collar
variable {H : BallOperations} {e : Reparametrization.PreservesIdentity H}
open Manifold.SupportedIsotopy

structure Evaluation (A : Region (PieceInclusion.cut e)) (C : AnnularTrace.DGAlgebra) where
   emptyBoundary : A.TrivialBoundary
   evaluate : Region.Filling.SkeinModule A →ₗ[ℂ] C.differentialAlgebra.CohomologyRing
   evaluate_mem (x : Region.Filling A) : evaluate x.cls ∈ C.differentialAlgebra.ringGrading.component (Meridian.Transport.Bidegree.bidegree x)
   evaluate_empty : evaluate emptyBoundary.empty.underlying.cls = 1
   evaluate_stack (a b : ThomCollapse.CompactSurface CappedManifold) (u : a.support ⊆ A.freeRegion) (v : b.support ⊆ A.freeRegion)
         (i : DisjointProjections a b) (w : (ThomCollapse.CompactSurface.union a b i.disjoint).support ⊆ A.freeRegion) :
      evaluate (BareSurface.toFilling (V := PieceInclusion.cut e) (ThomCollapse.CompactSurface.union a b i.disjoint) emptyBoundary w).cls =
        evaluate (BareSurface.toFilling (V := PieceInclusion.cut e) a emptyBoundary u).cls*evaluate (BareSurface.toFilling (V := PieceInclusion.cut e) b emptyBoundary v).cls

open Height

/-- Relative patch with fixed-lift slot/seam model. -/
structure LiftedEvaluation (A : Region (PieceInclusion.cut e)) {D : AnnularTrace.CylinderCategory}
    {p : D.Obj} (C : AnnularTrace.PhaseCover D p) where
   unphased : Evaluation A (D.endAlgebra p)
   evaluate : PhasedModule A →ₗ[ℂ] C.baseAlgebra.differentialAlgebra.CohomologyRing
   forget_evaluate x : (C.forgetAlgebraHom 0).cohomologyHom (evaluate x) = unphased.evaluate (Region.PhasedModule.forget A x)
   exists_lift (x : ThomCollapse.NullSurface CappedManifold) (u : x.nullHomotopy.support ⊆ A.freeRegion) : ∃ p : Region.PhasedFilling A,
           p.underlying = BareSurface.toFilling (V := PieceInclusion.cut e) x.surface unphased.emptyBoundary (x.support_sub.trans u)

end SlotFraming.PieceInclusion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.PartialDiffeomorph
open ExoticSphere CapGluing
open Cap Skein ParallelCore Skein.Sector
open WesternCollar
open OAI.Algebra.BigradedComplex

namespace SlotFraming
open Collar.Height
open Incidence (Corridor)
open _root_.OAI.Geometry.ExoticSphere.WesternCollar.Orientation (induced)
open SlotChart SlotChart.End

structure ClosureData (C : AnnularTrace.CoreRepresentation) where
   annulus : AnnularTrace.AnnularClosure C
   lift : AnnularTrace.LiftedClosure annulus
   evenCentral : AnnularTrace.EvenCentral (A := annulus.endAlgebra) (B := annulus.endAlgebra) (DGAlgHom.id annulus.endAlgebra.differentialAlgebra)

namespace ClosureData
variable {C : AnnularTrace.CoreRepresentation} (d : ClosureData C)

abbrev endAlgebra := d.annulus.endAlgebra

abbrev liftedAlgebra := d.lift.endAlgebra

abbrev forgetLift := (d.lift.cover.forgetAlgebraHom 0)

variable {H : BallOperations} (a : Reparametrization.PreservesIdentity H)

abbrev TubeComparison (T : FramedTube (PieceInclusion.cut a).X) :=
  AnnularTrace.Tube.Comparison d.annulus d.lift T true

abbrev SlotComparison (k : Corridor) (b : End) := d.TubeComparison a (Shear.tube k b)

end ClosureData

variable {H : BallOperations} (u : Reparametrization.PreservesIdentity H)
  (C : AnnularTrace.CoreRepresentation)
open PieceInclusion

abbrev includeSlotTube (u : Reparametrization.PreservesIdentity H) (k : Corridor) (s : End) :=
  (includeFilling (W := PieceInclusion.cut u) Region.TrivialBoundary.idle
      (emptyPiece_nil induced u k) (A := AnnularTrace.Tube.zone (W := PieceInclusion.cut u)
        (Shear.tube k s)) (Shear.region_subset_slot induced u k s))

structure SlotComparison (k : Corridor) where
   concordance : AllPositive induced
   closure (b : End) : ClosureData C
   evaluation b : LiftedEvaluation (emptyPiece induced u k) (closure b).lift.cover
   comparison b : (closure b).SlotComparison u k b
   evaluate_include b x : (evaluation b).unphased.evaluate (includeSlotTube (H := H) u k b x) = (comparison b).evaluate x

   liftArrow : AnnularTrace.DGAlgebraHom (closure source).liftedAlgebra (closure target).liftedAlgebra
   rawArrow : AnnularTrace.DGAlgebraHom (closure source).endAlgebra (closure target).endAlgebra
   liftArrow_quasiIso : liftArrow.cochainMap.QuasiIso
   rawArrow_quasiIso : rawArrow.cochainMap.QuasiIso
   forget_homotopic : AnnularTrace.ChainHomotopic (liftArrow.compose (closure target).forgetLift) ((closure source).forgetLift.compose rawArrow)
   evaluation_natural x : (evaluation target).unphased.evaluate x = rawArrow.cohomologyHom ((evaluation source).unphased.evaluate x)

end SlotFraming

end

end OAI.Geometry.ExoticSphere

/-! ## Placement and transport of the marks -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Function _root_.Manifold Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing CapGluing
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG Skein.Isotopy
open Cap ParallelCore Skein.Sector
open OAI.Algebra.BigradedComplex

namespace SlotFraming.MarkedTube
open WesternCollar
open WesternCollar.Orientation
open SlotChart SlotChart.End Incidence Collar.Height Skein.AnnularTrace.Tube
variable {H : BallOperations} {u : Reparametrization.PreservesIdentity H}
  {C : AnnularTrace.CoreRepresentation}

open PieceInclusion
open _root_.OAI.Geometry.ExoticSphere.WesternCollar.Orientation (induced)
open CapChart.Edge25

variable (u)

abbrev markedPair : IndexedFilling (PieceInclusion.cut u) := InsetTube.markedPair induced u

abbrev torusMark : SeparatingCut.ParallelTori (markedPair u) InsetTube.markedTube :=
  (Tube.Filling.closedPair_framed (S := PieceInclusion.cut u) InsetTube.markedTube)

lemma region_subset_band :
    region (W := PieceInclusion.cut u) InsetTube.markedTube ⊆
      (PieceInclusion.cut u).gap InsetTube.band.lo InsetTube.band.hi :=
  (knotRegion induced u).trans (free_subset_gap induced u 8)

def markedCylinder :
    PhasedFilling (InsetTube.band.α (PieceInclusion.cut u)) (InsetTube.band.β
        (PieceInclusion.cut u)) :=
  (torusMark u).action (InsetTube.betweenCuts_marked induced u)

end SlotFraming.MarkedTube

end

end OAI.Geometry.ExoticSphere
