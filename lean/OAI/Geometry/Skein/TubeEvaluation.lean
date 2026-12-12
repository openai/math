import OAI.Geometry.Skein.FillingDegree
import OAI.Geometry.Skein.UnlinkLabels

/-!
Gluing along a sector of the tube gives a pairing on fillings. A degree-zero filling missing a
meridian evaluates to a multiple of the vacuum.
-/

namespace OAI.Geometry.Skein.DiskLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates IsotopySupport
noncomputable section

open Substitution DotInsertion Puncture Khovanov Metric
open Compression
namespace VacuumLabel

private lemma exists_disjoint_ball : ∃ B : EmbeddedBall ℬ, B.body ⊆ disk 4\framedPlane.support := by
 have p : (disk 4\framedPlane.support).Nonempty := by
   refine nonempty_iff_ne_empty.2 ?_; rw [ne_eq, sdiff_eq_empty]; intro t; exact framedPlane.support_not_mem_nhds 0 (mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) t)
 obtain ⟨x, i⟩ := p
 let c := ProductCharts.translate AmbientSpace x
 have u : ℬ.PreservesOrientation ℬ c.toPartialDiffeomorph := by
   rw [ℬ.chart_preservesOrientation_iff]; intro y j; change 0 < (c.toPartialDiffeomorph.tangent y).det; rw [tangent, mfderiv_eq_fderiv, show (c.toPartialDiffeomorph : AmbientSpace→AmbientSpace) = (fun y => id y+x) from rfl, fderiv_add_const, fderiv_id, show (ContinuousLinearMap.id ℝ AmbientSpace).det = 1 from LinearMap.det_id]; norm_num
 have a : c 0 = x := zero_add _; let K := c ⁻¹' (disk 4 \ framedPlane.support)
 obtain ⟨s, b, v⟩ :=
   exists_compression (u := (show K ∈ 𝓝 0 from c.continuous.continuousAt.preimage_mem_nhds
         ((isOpen_ball.sdiff framedPlane_closed).mem_nhds (a.symm ▸ i))))
     (isCompact_closedBall (0 : AmbientSpace) 1)
 refine ⟨⟨(Compression.compress s b).toPartialDiffeomorph.trans c.toPartialDiffeomorph,
       fun _ _ => ⟨trivial, trivial⟩, ℬ.preservesOrientation_comp (compress_positive _ b) u⟩, ?_⟩
 rintro y ⟨t, p, rfl⟩; exact v (mem_image_of_mem _ p)

private abbrev emptyBall (H : BallOperations) : DiskReading.IndexedFilling H FramedLink.empty :=
  ⟨0, Diagram.vacuumLinks, 0, BallOperations.emptyDiagram, Diagram.vacuumVal H⟩

lemma diskValue_eq {H : BallOperations} (s : EvaluationLaws H) (v : (emptyBall H).list.evaluation =
      0) :
    (diskFilling (H := H)).evaluation = 0 := by
 let C := emptyBall H
 let w := (C.ball.surface)
 let t := C.ball.surface
 have h : H.enclose C.ball C.deg C.labels = 0 := by
   rw [Filling.evaluation_list] at v; change includeLabel H _ C.degree (H.enclose C.ball C.deg C.labels) = 0 at v
   exact (show Injective (includeLabel H FramedLink.empty C.degree) from DFinsupp.single_injective)
     (v.trans (map_zero (includeLabel ..)).symm)
 obtain ⟨B, u⟩ := exists_disjoint_ball
 let F : DiskReading.Slot H := C.parent B
 have p : F.Matches framedPlane := by
    constructor; exact (u (B.center_body _)).2
    intro z k v
    filter_upwards [(B.chart.continuousAt (B.disk_subset_source k)).eventually
        (framedPlane_closed.isOpen_compl.mem_nhds (u (mem_image_of_mem _ k)).2)] with y v
    rw [show F.link = FramedLink.empty from rfl, FramedLink.empty_cone, show F.port = B from rfl, framedPlane.frame_zero_off_support _ v]; rfl
 let t' : DiskReading.Filling H unknot := { holes := [F], sheet := framedPlane, valid := {
   apart:=by simp
   fits := fun a w => List.mem_singleton.mp w|>.symm ▸ (show F.port.body ⊆ disk 4 from u.trans sdiff_subset)
   matching := fun i w => (List.mem_singleton.mp w).symm ▸ p
   outerCollar := framedPlane_germ
   compact:=by rw [inter_right_comm]; exact compact_planeDisk.inter_right (slotInteriors_open _).isClosed_compl } }
 let r := diskFilling (H := H)
 have j : t'.evaluation = r.evaluation := s.substitute {
    L := FramedLink.empty
    u := C
    t := B
    l := []
    r := []
    first:=rfl
    second := List.Forall₂.nil
    unchange := fun _ _ => rfl
    within := fun x p => by
      change (FramedSubmanifold.pushforward (FramedSubmanifold.empty AmbientSpace AmbientSpace 2)
          _).frame x = framedPlane.frame x
      rw [FramedSubmanifold.pushforward_empty, framedPlane.frame_zero_off_support _ (u (B.inside_sub p)).2]; rfl }
 have t : t'.evaluation = (0 : ℂ) • t'.evaluation+(0 : ℂ) • t'.evaluation := by
    refine s.linear ⟨[],[], B, FramedLink.empty, C.degree, H.enclose C.ball C.deg C.labels,
        H.enclose C.ball C.deg C.labels, ?_, rfl, rfl, rfl, rfl⟩
    set_option backward.isDefEq.respectTransparency false in simp only [zero_smul, zero_add]; change [Slot.mk B _ _ _] = _; rw (transparency := .default) [h]; rfl
 exact j.symm.trans (by simpa using t)

variable (F : DiagramChoice) (G : F.BallOperations) (s : EvaluationLaws (F.labels G))
local notation "H" => (F.labels G)
private abbrev diagram := emptyBall (F.labels G)

lemma degree_eq_zero : (diagram F G).degree = 0 := VacuumNormalization.ordinaryGrade_empty

open UnknotLabels

def vacuum : (F.labels G).Label FramedLink.empty 0 :=
  degree_eq_zero F G ▸ (show (F.labels G).Label FramedLink.empty
      (diagram F G).degree from (F.labels G).enclose (diagram F G).ball _ (diagram F G).labels)

lemma evaluation_heq :
    HEq ( (F.labels G).enclose (diagram F G).ball (diagram F G).deg (diagram F G).labels)
      (VacuumLabel.vacuum F G) := by
  unfold VacuumLabel.vacuum; apply HEq.symm; exact eqRec_heq (φ := fun j : Bidegree => (F.labels G).Label FramedLink.empty j) _ _
include s
lemma vacuum_ne_zero : VacuumLabel.vacuum F G ≠ 0 := by
 intro l
 have p : (diagram F G).list.evaluation = 0 := by
    rw [Filling.evaluation_list]
    have g (i j:Bidegree) (v:(H).Label FramedLink.empty i) (z:(H).Label FramedLink.empty j) (q:i=j) (p: HEq v z) : includeLabel H _ i v = includeLabel H _ j z := by cases q; cases eq_of_heq p; rfl
    rw [g _ _ _ _ (degree_eq_zero F G) (evaluation_heq F G), l, map_zero]
 have v : diskValue F G = 0 := diskValue_eq s p
 rw [← unitLabel_eq_diskValue] at v; exact unitLabel_ne_zero F G s ((show Injective (includeLabel ..) from DFinsupp.single_injective) (v.trans (map_zero (includeLabel ..)).symm))

lemma exists_vacuum_multiple (x : (F.labels G).Label FramedLink.empty 0) :
    ∃ c : ℂ, x = c • (VacuumLabel.vacuum F G) := by
 let B := F FramedLink.empty
 obtain ⟨v, t⟩ := EmptyLink.span B x; obtain ⟨i, m⟩ := EmptyLink.span B (VacuumLabel.vacuum F G)
 have p : i ≠ 0 := fun u => vacuum_ne_zero F G s (m.trans (by rw [u, zero_smul]; rfl))
 refine ⟨v/i, t.trans ?_⟩; change v • _ = (v/i) • (show B.normalizedCube.homology 0 from VacuumLabel.vacuum F G)
 rw [m, smul_smul, div_mul_cancel₀ v p]

def vacuumData : (F.labels G).VacuumAxioms := { shift_zero := VacuumNormalization.zeroShift, unitLabel := VacuumLabel.vacuum F G, unit_eval := evaluation_heq F G, exists_smul_unitLabel := exists_vacuum_multiple F G s, subsingleton_of_ne_zero := EmptyLink.homology_subsingleton _ }

end VacuumLabel

end

end OAI.Geometry.Skein.DiskLabels

namespace OAI.Geometry.Skein

open scoped Function Real BigOperators DirectSum Matrix
open Function Set
noncomputable section
namespace Sector.Meridian.Transport
open Skein SeparatingCut Region Arc BoundaryLink DiskReading Region.Filling AxisChart
  GeneratedSubspace Supertrace CorePair MatrixRepresentation
namespace TubeTrace

structure FiberHypotheses {R : ℝ} (u : OppositeFramings.outRadius < R) (H : BallOperations)
    (d : DotAction H) (P : AxisChart) where
 finite (L : FramedLink) : FiniteDimensional ℂ (Fiber H L)
 vacuumData : H.VacuumAxioms
 vacuum_ne_zero : vacuumData.unitLabel ≠ 0
 matrixModel : MatrixModel R u H d P

variable {S : Ambient} {T : FramedTube S.X}
section
variable {R : ℝ} {h : R < 1} {E : BoundaryLink R}
variable (u : OppositeFramings.outRadius < R) (P : AxisChart) (q : P.PreservesOrientation T)
  (p : EvaluationLaws S.ballData) (d : DotAction S.ballData) (s : FiberHypotheses u S.ballData d P)
include s

lemma parity_preserves_subspace :
    MapsSubspace (generatedSubspace h P q p d u E) (generatedSubspace h P q p d u E)
      (parityOperator S.ballData (P.rimLink E)) := by
  have h :
      generatedSubspace h P q p d u E ≤ (generatedSubspace h P q p d u E).comap
        (parityOperator S.ballData (P.rimLink E)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨g, v, d', w, rfl⟩; obtain ⟨i, I⟩ := v.graded_intertwining; change parityOperator S.ballData (P.rimLink E) _ ∈ generatedSubspace h P q p d u E
    rw [show parityOperator _ _ _ = _ from DFunLike.congr_fun I d']; rw [parity_corePair P s.matrixModel]
    exact Submodule.smul_mem _ (sgn i) (Submodule.subset_span ⟨_, v, d', w, rfl⟩)
  exact fun _ p => h p

end
section
open PairedTrace
variable {R : ℝ} (h : R < 1) (q' : OppositeFramings.outRadius < R) (P : AxisChart)
  (q : P.PreservesOrientation T) (p : EvaluationLaws S.ballData) (d : DotAction S.ballData)
  (s : FiberHypotheses q' S.ballData d P)
include s in
def cyclicTrace : CyclicEvaluation T h (ℂ × ℂ) where
  pair u A B := (composeTransport h A B P q p u).compr₂ (pairedSupertrace h q' P q p d A)
  rotate u A B f g := by
    let F := P.transportMap q p f; let G := P.transportMap q p g
    let hA : FiniteDimensional ℂ (P.FiberSpace S.ballData A) := s.finite _
    let hB : FiniteDimensional ℂ (P.FiberSpace S.ballData B) := s.finite _
    let I := GeneratedSubspace.generatedSubspace h P q p d q' A; let J := GeneratedSubspace.generatedSubspace h P q p d q' B
    let S' := parityOperator S.ballData (P.rimLink A); let R' := parityOperator S.ballData (P.rimLink B)
    change pairedSupertrace h q' P _ _ _ A _ = _ • pairedSupertrace h q' P _ _ _ B _
    rw [pose_cls, pose_cls, show (recast ((u.sector_complement_complement (E := A)
            (D := B) h T).symm) g) = AxisChart.next g from rfl, ← P.phaseShift q p g]
    apply Prod.ext
    · change supertrace S' (F.comp G) = (koszulSign (weight SeparatingCut.Slot.h f.slots)
          (weight SeparatingCut.Slot.h g.slots)) • supertrace R' (G.comp F)
      exact Supertrace.cyclic (Supertrace.transport_intertwines_parity P q p f)
        (Supertrace.transport_intertwines_parity P q p g)
    · change supertrace (Compression.compress I S') (Compression.compress I (F.comp G)) =
        koszulSign (weight SeparatingCut.Slot.h f.slots) (weight SeparatingCut.Slot.h g.slots) •
        supertrace (Compression.compress J R') (Compression.compress J (G.comp F))
      let m := transport_preserves_subspace P q p d q' f; let n := transport_preserves_subspace P q p d q' g
      rw [Compression.compress_comp G n F m, Compression.compress_comp F m G n]; exact Supertrace.cyclic
        (Compression.restrict_intertwines F m R' S' _ (parity_preserves_subspace q' P q p d s) (parity_preserves_subspace q' P q p d s) (Supertrace.transport_intertwines_parity P q p f))
        (Compression.restrict_intertwines G n S' R' _ (parity_preserves_subspace q' P q p d s) (parity_preserves_subspace q' P q p d s) (Supertrace.transport_intertwines_parity P q p g))
  slide a b c u v A B C F G H := by
    change pairedSupertrace h q' _ _ _ _ A (composeTransport _ _ _ _ _ _ _ _ _) =
      pairedSupertrace h q' _ _ _ _ _ (composeTransport _ _ _ _ _ _ _ _ _)
    rw [pose_cls, pose_cls, ← P.transportMap_comp q p G F v, ← P.transportMap_comp q p H G u,
        LinearMap.comp_assoc]

include s in
def tubeTrace := (cyclicTrace h q' P q p d s).tubeMap

include s in
lemma tubeTrace_glued (i : CutData R) (x y) : tubeTrace h q' P q p d s
     ((i.arc.completes_complement.gluing h (E := i.firstLink) (D := i.secondLink)).sewUnphased x
         y) = pairedSupertrace h q' P q p d i.firstLink (composeTransport h i.firstLink i.secondLink
         P q p i.arc x y) :=
  (cyclicTrace h q' P q p d s).tubeMap_sew i x y

end
open PairedTrace
variable {R : ℝ} (h : R < 1) (u : OppositeFramings.outRadius < R) (P : AxisChart)
  (q : P.PreservesOrientation T) (p : EvaluationLaws S.ballData) (d : DotAction S.ballData)
  (s : FiberHypotheses u S.ballData d P)
variable (w : d.SlideLaws)
variable (U : MatrixModel R u S.ballData d P)

include w in
private lemma compress_corePair {f : Module.End ℂ (P.FiberSpace S.ballData (corePair u))}
    (e : MatrixModel.CommutesWithDots d f) :
    Compression.compress (GeneratedSubspace.generatedSubspace h P q p d u (corePair u)) f =
      U.top f • LinearMap.id := by
  let K := GeneratedSubspace.generatedSubspace h P q p d u (corePair u)
  have a : K = Submodule.span ℂ {U.basisVector} :=
    (corePair_eq_generator h P q p d u w).trans U.range_square
  have g : ∀ (x : P.FiberSpace S.ballData (corePair u)), x ∈ K → f x = U.top f • x := by
    intro x p
    rw [a, Submodule.mem_span_singleton] at p; obtain ⟨c, y⟩ := p; subst x
    rw [map_smul, U.basisVector_eigen e, smul_comm]
  have v : MapsSubspace K K f := fun x p=> by rw [g x p]; exact K.smul_mem _ p
  rw [Compression.compress_eq_restrict f v]
  exact LinearMap.ext (fun x => Subtype.ext (g x x.prop))

include w s in
theorem pairedSupertrace_corePair (f : Module.End ℂ (P.FiberSpace S.ballData (corePair u)))
    (e : MatrixModel.CommutesWithDots d f) :
    pairedSupertrace h u P q p d (corePair u) f = (3 * U.top f + U.invariant f, U.top f) := by
  let K := GeneratedSubspace.generatedSubspace h P q p d u (corePair u)
  have a : K = Submodule.span ℂ {U.basisVector} :=
    (corePair_eq_generator h P q p d u w).trans U.range_square
  let : FiniteDimensional ℂ (P.FiberSpace S.ballData (corePair u)) := s.finite _
  have v : Module.finrank ℂ K=1 := by rw [a, finrank_span_singleton U.basisVector_ne_zero]
  unfold pairedSupertrace; rw [Supertrace.parity_corePair P U]
  apply Prod.ext
  · exact U.trace_eq e
  · change Supertrace.supertrace (Compression.compress K LinearMap.id) (Compression.compress K f) =
      U.top f
    rw [compress_corePair h u P q p d w U (f := LinearMap.id) rfl, U.top_of_id, one_smul]
    rw [compress_corePair h u P q p d w U e]
    rw [Supertrace.supertrace_apply, LinearMap.id_comp, map_smul, LinearMap.trace_id, v]; simp

include s
private lemma span_vacuum :
    Submodule.span ℂ {includeLabel S.ballData FramedLink.empty 0 s.vacuumData.unitLabel}=⊤ := by
  apply top_le_iff.mp; intro x hx
  refine DirectSum.induction_on x (Submodule.zero_mem _) (fun j a => ?_)
    (fun _ _ => Submodule.add_mem _)
  by_cases v : j = 0; subst j
  · obtain ⟨y, e⟩ := s.vacuumData.exists_smul_unitLabel a; change includeLabel S.ballData _ _ _ ∈ _; rw [e, map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · have := s.vacuumData.subsingleton_of_ne_zero j v; rw [Subsingleton.elim a 0, map_zero]; exact Submodule.zero_mem _

private lemma vacuum_finrank :
    Module.finrank ℂ (P.FiberSpace S.ballData (emptyBoundaryLink R)) = 1 := by
  unfold AxisChart.FiberSpace; rw [P.rimLink_empty, ← finrank_top, ← span_vacuum u P d s, finrank_span_singleton];
  have e : Injective (includeLabel S.ballData FramedLink.empty 0) := DFinsupp.single_injective
  exact (map_ne_zero_iff _ e).2 s.vacuum_ne_zero

include w in
lemma pairedSupertrace_empty (f : Module.End ℂ (P.FiberSpace S.ballData (emptyBoundaryLink R))) :
    pairedSupertrace h u P q p d (emptyBoundaryLink R) f = (LinearMap.trace ℂ _ f, 0) := by
  unfold pairedSupertrace
  rw [Supertrace.parity_emptyBoundary P R s.vacuumData]
  apply Prod.ext
  · rfl
  · let K := GeneratedSubspace.generatedSubspace h P q p d u (emptyBoundaryLink R)
    let : Subsingleton K := by unfold K; rw [empty_eq_bot h P q p d u w]; infer_instance
    change Supertrace.supertrace _ (Compression.compress K f) = 0
    rw [Subsingleton.elim (Compression.compress K f) 0, map_zero]

lemma trace_id_empty :
    LinearMap.trace ℂ (P.FiberSpace S.ballData (emptyBoundaryLink R)) LinearMap.id = 1 := by
  let : FiniteDimensional ℂ (P.FiberSpace S.ballData (emptyBoundaryLink R)) := s.finite _
  rw [LinearMap.trace_id, vacuum_finrank u P d s, Nat.cast_one]

end TubeTrace
end Sector.Meridian.Transport

namespace Tube.LabelData
open DiskLabels DiskLabels.SphereCharts
open Skein DiskReading SeparatingCut BallSplitting Khovanov ExoticSphere.ParallelCore Sector
  Sector.Meridian
open Sector.Meridian.Arc Sector.Meridian.Transport Sector.Meridian.Transport.TubeTrace

/-- Exactly for tilted axes. -/
structure Ranks (H : BallOperations) (d : DotAction H) where
  vacuum : H.VacuumAxioms
  vacuum_ne_zero : vacuum.unitLabel ≠ 0
  finite (L : FramedLink) : FiniteDimensional ℂ (Fiber H L)
  tilt (R : ℝ) (u : OppositeFramings.outRadius < R) (A : AxisChart.OrthogonalMap) : CorePair.MatrixModel R u H d (Unlink.tiltedAxis A)

structure Data (H : BallOperations) where
  dotOperator : DotAction H
  laws : EvaluationLaws H
  dots : dotOperator.SlideLaws
  ranks : Ranks H dotOperator

abbrev Data.rankData {H} (U : Data H) {R : ℝ} (u : OppositeFramings.outRadius < R)
    (A : AxisChart.OrthogonalMap) :
    FiberHypotheses u H U.dotOperator (Unlink.tiltedAxis A) :=
  ⟨U.ranks.finite, U.ranks.vacuum, U.ranks.vacuum_ne_zero, U.ranks.tilt R u A⟩

variable {S : Ambient}

abbrev tilt (T : FramedTube S.X) := (exists_adapted_tilt T).choose

abbrev adaptedArc (T : FramedTube S.X) := Unlink.tiltedAxis (tilt T)

theorem adaptedArc_conforms (T : FramedTube S.X) : (adaptedArc T).PreservesOrientation T :=
  (exists_adapted_tilt T).choose_spec

def fromDiagram (F : DiagramChoice) (G : F.BallOperations) (p : EvaluationLaws (F.labels G))
    (w : SplitFillingsSpan (F.labels G)) :
    Data (F.labels G) :=
  ⟨UnknotLabels.mark F G p, p, DotNaturality.dot_compatible .., ⟨VacuumLabel.vacuumData F G p,
        VacuumLabel.vacuum_ne_zero F G p, fun L => inferInstanceAs
        (Module.Finite ℂ (Diagram.normalizedCube (F L)).totalHomology),
        fun _R u a => Classical.choice (Unlink.MatrixBasis.nonempty_rankData F G p w a u)⟩⟩

end Tube.LabelData

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.Tube.Filling

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut CoreLoop BallSplitting
open ExoticSphere.ParallelCore Sector
open DiskReading Sector.Region Sector.Region.Filling Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport CoreLoop.ClosedEvaluation

noncomputable section

open EulerShift Retiming Sector.Meridian.Transport.Bidegree
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (paintable : OppositeFramings.outRadius < R)
  (h : R < 1)
variable (U : Arc)

abbrev identitySector (D : PhasedBoundaryLink R) := (D.sectorId T h U).underlying

abbrev closedProfile (D : PhasedBoundaryLink R) := (D.closure T h).underlying

lemma sew_identity (D : PhasedBoundaryLink R) :
    sew (h := h) U D (identitySector T h U.complement D).cls (identitySector T h U D).cls =
    (closedProfile T h D).cls := by
  rw [identitySector, identitySector, closedProfile, ← Region.PhasedModule.forget_cls,
      ← Region.PhasedModule.forget_cls, ← Region.PhasedModule.forget_cls, sew, ← Gluing.sew_forget,
      PhasedBoundaryLink.sew_identity T h D U.completes_complement]

abbrev vacuum := closedProfile T h (PhasedBoundaryLink.empty R)

abbrev pair := closedProfile T h (PhasedBoundaryLink.cores paintable)

private def parallelTorus (T : FramedTube S.X) (s) :=
  (T.parallelTorus (parallelPoint s)).changeFrame (basisOn s)

private lemma compact_parallelTorus (s) : IsCompact (parallelTorus T s).support :=
  T.parallelTorus_compact _

private lemma pairwise_disjoint :
    Pairwise (fun i j : Bool => Disjoint (parallelTorus T i).support (parallelTorus T j).support) :=
  fun _ _ p => T.parallelTorus_disj (parallelPoint_ne p)

def parallelPair (T : FramedTube S.X) : FramedSubmanifold AmbientSpace S.X 2 :=
  FramedSubmanifold.union (parallelTorus T) (fun s => (compact_parallelTorus T s).isClosed)
    (pairwise_disjoint T)

theorem compact_parallelPair : IsCompact (parallelPair T).support := by
  rw [parallelPair, FramedSubmanifold.union_support]; exact isCompact_iUnion (compact_parallelTorus T)

def closedPair : SeparatingCut.IndexedFilling S :=
  ⟨0, Diagram.vacuumLinks, 0, Diagram.closedSheet S.orientation (parallelPair T)
      (compact_parallelPair T) Diagram.vacuumLinks, Diagram.vacuumVal S.ballData⟩

lemma closedPair_framed : SeparatingCut.ParallelTori (closedPair T) T := by
  constructor
  · simp [record, closedPair]
  · change (parallelPair T).support = _
    rw [parallelPair, FramedSubmanifold.union_support]; exact iUnion_congr (fun s => T.parallelTorus_support (parallelPoint s))
  intro s z a
  change (parallelPair T).frame _ _ = _
  have d : T.sliceMap (parallelPoint s) z ∈ (parallelTorus T s).support :=
    (T.parallelTorus_support (parallelPoint s)).symm ▸ mem_range_self z
  rw [parallelPair, FramedSubmanifold.union_frame _ _ _ d]; exact congrArg (basisOn s) (T.parallelTorus_frame _ _ _)

lemma extendByEmpty_pair :
    (ClosedEvaluation.fullSlice S).representative (extendByEmpty (pair T paintable h)) =
      record (closedPair T) := by
  apply RelativeFilling.ext; · exact (closedPair_framed T).slots.symm
  apply FramedSubmanifold.ext_frame; funext x
  by_cases p : x ∈ closedRegion T R
  · refine (extendByEmpty_on (pair T paintable h) p).self_of_nhds.trans ?_
    exact congrArg (fun v : FramedSubmanifold AmbientSpace S.X 2 => v.frame x)
      (PhasedBoundaryLink.torusSheet_cores T paintable (closedPair_framed _))
  have q : x ∉ openRegion T R := mt (fun u => openRegion_subset T R u) p
  exact (extendByEmpty_off (pair T paintable h) q).self_of_nhds.trans
    (PhasedBoundaryLink.core_vanishes_outside T paintable (closedPair_framed _) h _ q).2.symm

section grade
variable (e : HasEulerShift S.ballData)
local notation "ρ" => eulerGrading e
include e

lemma degree_pair : bidegree (pair T paintable h) = 0 := by
  rw [← degree_extendByEmpty, ←representative_degree e (fullSlice S), extendByEmpty_pair]; exact (closedPair_framed T).deg (ρ)

omit e in
lemma degree_closedProfile (D : PhasedBoundaryLink R) :
    bidegree (identitySector T h U.complement D)+bidegree (identitySector T h U D) =
      bidegree (closedProfile T h D) := by
  rw [←degree_weld]
  let w := U.completes_complement.phasedGluing T h D D
  let a := identitySector T h U.complement D; let b := identitySector T h U D; let x := closedProfile T h D
  unfold bidegree
  have q : puncturedSheet (w.glueFilling a b) = puncturedSheet x := by
    ext x'; have d : (w.glueFilling a b).puncturedRegion = x.puncturedRegion := rfl
    rw [puncturedSheet, d, puncturedSheet]; by_cases k : x' ∈ (tubeRegion T R h).carrier
    · have u :
          x' ∈ (U.complement.phasedSector T h D D).carrier ∪ (U.phasedSector T h D D).carrier :=
            w.cover ▸ k
      simp only [mem_inter_iff, ← FramedSubmanifold.frame_ne]
      rw [show (w.glueFilling a b).sheet.frame x' = x.sheet.frame x' from u.elim
          (fun i => (w.glueFilling_left a b x' i).self_of_nhds)
          (fun i => (w.glueFilling_right a b x' i).self_of_nhds)]
    exact iff_of_false (fun y => k y.2.1) (fun y => k y.2.1)
  rw [q]; rfl

end grade

variable (A : LabelData.Data S.ballData)
local notation "Ⓟ" => (LabelData.adaptedArc T)

abbrev tubeEvaluation : TubeModule T R h →ₗ[ℂ] (ℂ × ℂ) :=
  TubeTrace.tubeTrace h paintable Ⓟ (LabelData.adaptedArc_conforms T)
    A.laws A.dotOperator (A.rankData paintable (LabelData.tilt T))

private lemma tubeEvaluation_sew (D : PhasedBoundaryLink R) (i j : CutAngle) (r : mainArc i j = U)
    (F : Region.Filling (U.complement.phasedSector T h D D))
    (G : Region.Filling (U.phasedSector T h D D)) :
    tubeEvaluation T paintable h A (sew (h := h) U D F.cls G.cls) =
      PairedTrace.pairedSupertrace h paintable Ⓟ (LabelData.adaptedArc_conforms T) A.laws
        A.dotOperator (forgetPhase D)
       ((Ⓟ).transportMap (LabelData.adaptedArc_conforms T) A.laws
           (Gauge.replay T h U.complement D F) ∘ₗ (Ⓟ).transportMap (LabelData.adaptedArc_conforms T)
           A.laws (Gauge.replay T h U D G)) := by
  subst U
  rw [sew, Gluing.sewUnphased_cls]
  let k : CutData R := ⟨i, j, forgetPhase D, forgetPhase D⟩
  let Q := k.arc.completes_complement.gluing h (E := k.firstLink) (D := k.secondLink) (T := T)
  let f := Gauge.replay T h k.arc.complement D F; let g := Gauge.replay T h k.arc D G
  change tubeEvaluation T _ _ _ ((Q.glueFilling f g).cls) = _
  rw [← Gluing.sewUnphased_cls, tubeEvaluation, TubeTrace.tubeTrace_glued h paintable _ (LabelData.adaptedArc_conforms T) A.laws A.dotOperator (A.rankData paintable (LabelData.tilt T)) k, PairedTrace.pose_cls]; rfl

private lemma map_identitySector (D : PhasedBoundaryLink R) :
    (Ⓟ).transportMap (LabelData.adaptedArc_conforms T) A.laws (Gauge.replay T h U D
        (identitySector T h U D)) = LinearMap.id :=
  (Ⓟ).transportMap_id (LabelData.adaptedArc_conforms T) A.laws _ rfl (fun _ _ => rfl)

lemma tubeEvaluation_vacuum : tubeEvaluation T paintable h A (Filling.vacuum T h).cls = (1, 0) := by
  let a := ExoticSphere.SectorClosure.semicircle
  rw [Filling.vacuum, ← sew_identity T h a (PhasedBoundaryLink.empty R),
      tubeEvaluation_sew T paintable h a A (PhasedBoundaryLink.empty R) _ _ rfl,
      map_identitySector T h a.complement A, map_identitySector T h a A]
  exact (TubeTrace.pairedSupertrace_empty h paintable Ⓟ (LabelData.adaptedArc_conforms T) A.laws
      A.dotOperator (A.rankData paintable (LabelData.tilt T)) A.dots LinearMap.id).trans
    (Prod.ext (TubeTrace.trace_id_empty paintable Ⓟ A.dotOperator (A.rankData paintable (LabelData.tilt T))) rfl)

lemma tubeEvaluation_pair : tubeEvaluation T paintable h A (pair T paintable h).cls = (4, 1) := by
  let a := ExoticSphere.SectorClosure.semicircle
  rw [pair, ← sew_identity T h a (PhasedBoundaryLink.cores paintable),
      tubeEvaluation_sew T paintable h a A _ _ _ rfl, map_identitySector T h a.complement A,
      map_identitySector T h a A]
  let L := (A.rankData paintable (LabelData.tilt T)).matrixModel
  change PairedTrace.pairedSupertrace _ _ _ _ _ _ _ _ = _
  rw [LinearMap.id_comp, TubeTrace.pairedSupertrace_corePair h paintable Ⓟ _ _ A.dotOperator (A.rankData paintable (LabelData.tilt T)) A.dots L LinearMap.id rfl]; simp; ring

end

end OAI.Geometry.Skein.Tube.Filling

/-! ## When the marked openings do not sweep -/

namespace OAI.Geometry.Skein.Tube.VacuumLine

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut CoreLoop BallSplitting
open ExoticSphere.ParallelCore Sector
open DiskReading Sector.Region Sector.Region.Filling Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport CoreLoop.ClosedEvaluation

noncomputable section

open EulerShift Retiming Sector.Meridian.Transport.Bidegree Filling
open BallSplitting BallSplitting.Substitution BallSplitting.Substitution.EmptyBoundary
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {p : OppositeFramings.outRadius < R} {h : R < 1}
variable (A : LabelData.Data S.ballData) (su : SplitFillingsSpan S.ballData)

def AvoidsAngle (F : TubeDiagram T R h) : Prop := ∃ x : Circle, x ∉ faceAngle T '' totalSupport F

include su
private lemma exists_empty_multiple (W : Arc)
    (x : SkeinModule (W.phasedSector T h (PhasedBoundaryLink.empty R) (PhasedBoundaryLink.empty R)))
    (a : 0 < R) (v : S.ballData.VacuumAxioms) :
    ∃ c : ℂ, c • (identitySector T h W (PhasedBoundaryLink.empty R)).cls = x := by
  have k :
      (identitySector T h W (PhasedBoundaryLink.empty R)).cls =
        (TubeBoundary.emptyBoundary_of_emptyProfile T h W).vacuum.cls := by
    apply Filling.respects.reparametrization; exact .of_agree rfl (fun _ _ => congrFun (congrArg FramedSubmanifold.frame (TubeBoundary.torus_emptyProfile (R := R) T)) _)
  rw [k]; exact Submodule.mem_span_singleton.mp ((VacuumGeneration.span_vacuum_eq_top T a h W rfl su v (TubeBoundary.emptyBoundary_of_emptyProfile T h W)).symm ▸ Submodule.mem_top)

lemma exists_vacuum_multiple (F : TubeDiagram T R h) (k : AvoidsAngle F) (i : 0 < R)
    (v : S.ballData.VacuumAxioms) :
    ∃ c : ℂ, F.cls = c • (Filling.vacuum T h).cls := by
  obtain ⟨x, t⟩ := k
  have l := totalSupport_compact F
  have p : EmptyBoundary (tubeRegion T R h) := fun _ _ => EventuallyEq.rfl
  have r : ContinuousOn (faceAngle T) (totalSupport F) := fun y z =>
    (((standard T).symm.continuousAt (closedRegion_subset_target T h (openRegion_subset T R (totalSupport_subset_free p F z)))).fst).continuousWithinAt
  have w := l.image_of_continuousOn r
  let D : PhasedBoundaryLink R := PhasedBoundaryLink.empty R
  obtain ⟨b, rfl⟩ := Circle.exp_surjective x
  have e := Circle.exp.continuous.continuousAt.eventually (w.isClosed.isOpen_compl.mem_nhds t)
  obtain ⟨y, u, r, s'⟩ :=
    Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin : Ioi b∈𝓝[>] b)
        (inter_mem (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
            (by linarith [Real.pi_pos] : b < b+2*π))) (mem_nhdsWithin_of_mem_nhds e)))
  have s : y-b<2*π := by linarith [show y<b+2*π from r]
  let W : Arc := ⟨b, y, u, s⟩
  let Z := W.completes_complement.phasedGluing T h D D
  have absent (H : Arc) (a : faceAngle T '' totalSupport F ⊆ {H.endL}ᶜ)
      (b : H.endR ∉ faceAngle T '' totalSupport F) :
      ∀ y ∈ (H.phasedSector T h D D).edge, F.frame=ᶠ[𝓝 y] (H.phasedSector T h D D).boundaryFrame y := by
    intro x d
    refine EventuallyEq.trans ?_ ((TubeBoundary.emptyBoundary_of_emptyProfile T h H) _ d).symm
    by_cases v : x ∈ openRegion T R; swap
    · exact F.collar x ⟨H.closedSector_subset_closedRegion T d.1, v⟩
    have f : x ∉ totalSupport F := by
      intro e; have k : faceAngle T x ∈ faceAngle T '' totalSupport F := mem_image_of_mem _ e
      cases H.endpoint_of_mem_boundary T h D D _ d v with
      | inl m=> exact a k m
      | inr m=> exact b (m ▸ k)
    exact Eventually.mono (inter_mem ((openRegion_open T R h).mem_nhds v)
        (l.isClosed.isOpen_compl.mem_nhds f)) (fun _ n => frame_eq_zero_off_support F
        ((openRegion_subset T R) n.1) n.2)
  have E : W.endL ∉ faceAngle T '' totalSupport F := t
  have Y : W.endR ∉ faceAngle T '' totalSupport F := s'
  have hy (m : Circle) (z : m ∉ faceAngle T '' totalSupport F) :
      faceAngle T '' totalSupport F ⊆ {m}ᶜ :=
    fun x k v => z ((show x = m from v) ▸ k)
  have U : Z.SplitsAlong F := by
    refine ⟨?_, absent _ (W.completes_complement.ends_meet ▸ hy _ Y)
        (W.completes_complement.closes ▸ E), absent W (hy _ E) Y⟩
    intro x k
    change x ∈ W.complement.openSector T R ∪ W.openSector T R
    rw [openRegion_diff_meridians h W.completes_complement]
    have j := (mem_image_of_mem (faceAngle T) (show x ∈ totalSupport F from Or.inr k))
    exact ⟨F.bodies k, fun h => h.elim (fun m => E ((show _ = _ from m.2) ▸ j))
        (fun m => Y ((show _ = _ from m.2) ▸ j))⟩
  rw [← Z.evaluateSplit_sew F U]; unfold Gluing.evaluateSplit
  obtain ⟨c, m⟩ := exists_empty_multiple su W.complement (Z.leftPart F U).cls i v
  obtain ⟨d, n⟩ := exists_empty_multiple su W (Z.rightPart F U).cls i v
  rw [←m, ←n, map_smul, map_smul, LinearMap.smul_apply]; change ∃ c' : ℂ, _ • (d • (c • sew (T := T) (h := h) W D _ _)) = _
  rw [sew_identity T h W D, smul_smul, smul_smul]; exact ⟨_, rfl⟩

variable {J : Band} {w : closedRegion T R ⊆ S.gap J.lo J.hi} {B : Set S.X}
variable (b : PairEnclosure (T := T) (h := h) (PhasedBoundaryLink.cores p)
    ExoticSphere.SectorClosure.semicircle J w B) (e : HasEulerShift S.ballData)

variable (F : Region.Filling (ExoticSphere.SectorClosure.semicircle.complement.phasedSector T h
      (PhasedBoundaryLink.cores p) (PhasedBoundaryLink.cores p)))
  (G : Region.Filling (ExoticSphere.SectorClosure.semicircle.phasedSector T h
      (PhasedBoundaryLink.cores p) (PhasedBoundaryLink.cores p)))

abbrev coreGluing :=
  ExoticSphere.SectorClosure.semicircle.completes_complement.phasedGluing T h
    (PhasedBoundaryLink.cores p) (PhasedBoundaryLink.cores p)

end

end OAI.Geometry.Skein.Tube.VacuumLine
