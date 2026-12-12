import OAI.Geometry.ExoticSphere.MarkedGenerators
import OAI.Geometry.ExoticSphere.MarkedSectors
import OAI.Geometry.ExoticSphere.PairTransport
import OAI.Geometry.Skein.EnclosingBall

/-!
The vacuum and marked class lift to ball labels, while a diffeomorphism to the standard sphere
yields an evaluation ball whose rim misses the moved sheet.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

namespace MarkedBall
open Skein Skein.SeparatingCut Skein.CoreLoop
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Meridian
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc

variable {S : Ambient}
  {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc}
  {x y : ℝ}

structure AngularRetiming (T : FramedTube S.X) (U : Arc) (R : ℝ) (h : R < 1)
    (d : Reparametrization.TimeChange x y) where
  motion : PositiveDiffeomorph S
  cutoff : OpenSolidTorus → ℝ
  smooth : ContMDiff 𝓘(ℝ, SolidTorusModel) 𝓘(ℝ, ℝ) ∞ cutoff
  isotopy_supported : motion.IsotopicIn (U.openSector T R)
  realizes_retiming : Localization.Realizes T U cutoff d 1 motion

structure SectorCompression (T : FramedTube S.X) (U : Arc) (R x y l r : ℝ) where
  lo : ℝ
  hi : ℝ
  subset_arc : Icc lo hi ⊆ U.interiorInterval
  reparam : Reparametrization.TimeChange lo hi
  outerRadius : ℝ
  outerRadius_lt_one : outerRadius < 1
  lt_outerRadius : R < outerRadius
  retiming : AngularRetiming T U outerRadius outerRadius_lt_one reparam
  cutoff_eq_one_near v : v ∈ closedTube R → retiming.cutoff =ᶠ[𝓝 v] 1
  mapsTo : MapsTo reparam (Icc x y) (Icc l r)

end MarkedBall

end

end OAI.Geometry.ExoticSphere

/-! ## The full sheets, before the scoring projection -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

namespace MarkedBall
open Skein Skein.SeparatingCut Skein.CoreLoop
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling Skein.Sector.Meridian
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.FramedTube

variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc}
  {D : PhasedBoundaryLink R}

abbrev completeSector (F : Region.Filling (U.complement.phasedSector T h D D)) :=
  Tube.Filling.extendByEmpty
  ((U.completes_complement.phasedGluing T h D D).glueFilling F (D.sectorId T h U).underlying)

@[simp] lemma completeSector_slots (F : Region.Filling (U.complement.phasedSector T h D D)) :
    (completeSector (U := U) F).slots = F.slots :=
  (Tube.Filling.extendByEmpty_slots _).trans (List.append_nil _)

lemma completeSector_on_sector (F : Region.Filling (U.complement.phasedSector T h D D)) {x : S.X}
    (p : x ∈ U.complement.closedSector T R) :
    (completeSector F).frame x = F.frame x :=
  (Tube.Filling.extendByEmpty_on _ (U.complement.closedSector_subset_closedRegion T
        p)).self_of_nhds.trans
    ((U.completes_complement.phasedGluing ..).glueFilling_left F (D.sectorId T h U).underlying x
        p).self_of_nhds

lemma frame_eq_zero_outside (D : PhasedBoundaryLink R) {x : S.X} (g : x ∉ openRegion T R) :
    (D.torusSheet T).frame x = 0 :=
  ((⟨D.link, D.support_subset, D.closed⟩ : BoundaryLink R).torusSheet T).frame_zero_off_support _
     (mt ((⟨D.link, D.support_subset, D.closed⟩ : BoundaryLink R).support_subset_openRegion
           (a := x)) g)

lemma completeSector_off_sector (F : Region.Filling (U.complement.phasedSector T h D D)) {x : S.X}
    (p : x ∉ U.complement.closedSector T R) :
    (completeSector F).frame x = (D.torusSheet T).frame x := by
  let k := U.completes_complement.phasedGluing T h D D
  by_cases t : x ∈ closedRegion T R
  · have g :=
      (k.cover ▸ t : x ∈ (U.complement.phasedSector T h D D).carrier ∪
          (U.phasedSector T h D D).carrier).resolve_left p
    exact (Tube.Filling.extendByEmpty_on _ t).self_of_nhds.trans (k.glueFilling_right F
        (D.sectorId T h U).underlying x g).self_of_nhds
  have s : x ∉ openRegion T R := mt (@openRegion_subset S T R x) t
  exact (Tube.Filling.extendByEmpty_off _ s).self_of_nhds.trans (frame_eq_zero_outside D s).symm

lemma completeSector_id_sheet (T : FramedTube S.X) {R : ℝ} (h : R < 1) (D : PhasedBoundaryLink R)
    (U : Arc) :
    (completeSector (U := U) (D.sectorId T h U.complement).underlying).sheet = D.torusSheet T := by
  apply FramedSubmanifold.ext_frame; funext x
  by_cases p : x ∈ U.complement.closedSector T R
  · exact completeSector_on_sector _ p
  exact completeSector_off_sector _ p

lemma torus_eq_completeSector (T : FramedTube S.X) {R : ℝ} (h : R < 1) (D : PhasedBoundaryLink R)
    (J : Band) (b : closedRegion T R ⊆ S.gap J.lo J.hi) (U : Arc) :
    ClosedEvaluation.background (T := T) (h := h) D J b = completeSector (U := U)
      (D.sectorId T h U.complement).underlying := by
  let A := ClosedEvaluation.background (T := T) (h := h) D J b
  apply Filling.ext
  · rw [ClosedEvaluation.background, ClosedEvaluation.extendToAmbient_slots, completeSector_slots]; rfl
  rw [completeSector_id_sheet]; apply FramedSubmanifold.ext_frame; funext x
  by_cases p : x ∈ closedRegion T R
  · exact ClosedEvaluation.extendToAmbient_agrees J b (D.closure T h) x p
  exact (ClosedEvaluation.extendToAmbient_off J b _ x p).trans (frame_eq_zero_outside D
      (mt (@openRegion_subset S T R x) p)).symm

end MarkedBall

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section
namespace MarkedBall
open Skein Skein.SeparatingCut Skein.CoreLoop
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling Skein.Sector.Meridian
  Skein.Sector.Meridian.Arc
open Skein.Sector.Meridian.Transport
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open Skein.CoreLoop.ClosedEvaluation
variable {S : Ambient} {T : FramedTube S.X} {J : Band}
    {w : closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
local notation "h'" => Tube.tubeRadius_lt_one
local notation "R'" => Tube.tubeRadius
variable (B : EvaluationBall T J w pairedProfile)

def RimAvoidsSheet : Prop :=
  Disjoint B.ball.boundary ((pairedProfile.torusSheet T).pushforward B.motion.chart).support

lemma rim_eq_empty (p : RimAvoidsSheet B) : boundaryLink B = FramedLink.empty := by
  apply FramedLink.ext; apply FramedSubmanifold.ext_frame; funext x
  by_cases l : x ∈ (boundaryLink B).sheet.support
  · exfalso
    let f := B.ball
    let z := f.chart x.val
    have f' :=
      f.disk_subset_source (show x.val ∈ closedDisk 4 from Metric.sphere_subset_closedBall x.prop)
    have k : z ∈ ((boundaryLink B).cone.pushforward f.chart).support :=
      ((boundaryLink B).cone.mem_pushforward_apply f.chart f').2
      (by simpa using ((boundaryLink B).cone_radial 0 x).2 l)
    have a : z ∈ f.boundary := ⟨x.val, x.prop, rfl⟩
    have e : ((pairedProfile.torusSheet T).pushforward B.motion.chart).frame z = 0 :=
      ((pairedProfile.torusSheet T).pushforward B.motion.chart).frame_zero_off_support _
      (Set.disjoint_left.mp p a)
    have s (x) :
        (background (T := T) (h := h') pairedProfile J w).frame x =
          (pairedProfile.torusSheet T).frame x := by
      rw [torus_eq_completeSector T h' pairedProfile J w semicircle]
      exact congrArg (fun w : FramedSubmanifold AmbientSpace S.X 2 => w.frame x)
        (completeSector_id_sheet ..)
    have t :
        ((background (T := T) (h := h') pairedProfile J w).push B.motion B.isotopic.within).frame
          z = 0 := by
      rw [push_frame, s]; exact ((FramedSubmanifold.pushforward_frame (pairedProfile.torusSheet T) B.motion.chart (show z ∈ B.motion.chart.target from trivial)).symm.trans e)
    exact ( (B.link.cone.pushforward f.chart).frame_ne.mpr k)
      (((B.matches_cone z a).self_of_nhds).symm.trans t)
  exact (boundaryLink B).sheet.frame_zero_off_support x l

include B in
theorem exists_ball_rimAvoidsSheet_of_encloses {b : EmbeddedBall S.orientation}
    {m : PositiveDiffeomorph S}
    (t : m.IsotopicIn (ClosedEvaluation.fullSlice S).piece.freeRegion)
    (v : m.f '' sectorWall T ⊆ b.inside)
    (p : Disjoint b.boundary ((pairedProfile.torusSheet T).pushforward m.chart).support) :
    ∃ A : EvaluationBall T J w pairedProfile, A.ball = b ∧ A.motion = m ∧ RimAvoidsSheet A := by
  let E : EvaluationBall T J w pairedProfile := {
    motion := m
    isotopic := t
    ball := b
    contains_segments := B.contains_segments
    link := FramedLink.empty
    image_subset_interior := v
    matches_cone := by
      rw [torus_eq_completeSector (T := T) (U := semicircle)]
      have C : IsClosed ((pairedProfile.torusSheet T).pushforward m.chart).support := by
        rw [FramedSubmanifold.pushforward_diff_support (pairedProfile.torusSheet T) m.f]; exact ((BoundaryLink.compact_torusSheet (S := S) (T := T) h' (forgetPhase pairedProfile)).image m.f.continuous).isClosed
      intro x w
      rw [FramedLink.empty_cone, FramedSubmanifold.pushforward_empty]
      filter_upwards [C.isOpen_compl.mem_nhds (Set.disjoint_left.mp p w)] with z k
      change (((completeSector _).sheet.pushforward m.chart).frame z) = 0
      rw [completeSector_id_sheet]; exact ((pairedProfile.torusSheet T).pushforward m.chart).frame_zero_off_support _ k }
  exact ⟨E, rfl, rfl, p⟩

private lemma region_ne_univ : closedRegion T R' ≠ univ := by
  let r : ℝ := (R'+1)/2; have q : 0<r ∧ R'<r ∧ r<1 := by norm_num [r,Tube.tubeRadius]
  obtain ⟨v, g⟩ := exists_norm_eq (Euclidean 2) q.1.le
  let p : TorusTube := ((1, 1), v)
  have p' : p ∈ T.chart.source :=
    T.source_contains (show p ∈ openProduct 1 from ⟨trivial, Metric.mem_ball.mpr (by
    change dist v (0 : Euclidean 2) < 1; rw [dist_zero_right, g]; exact q.2.2)⟩)
  intro t
  obtain ⟨k, e, a⟩ := (t.symm ▸ Set.mem_univ (T.chart p) : T.chart p ∈ closedRegion T R');
  have h : k = p := T.chart.injOn_source (closedProduct_subset_source T R' h' e) p' a
  rw [h] at e
  exact q.2.1.not_ge (g ▸ mem_closedBall_zero_iff.mp e.2)

include B in
theorem exists_ball_rimAvoidsSheet_of_diffeomorph (v : S.X ≃ₘ⟮𝓡 4, 𝓡 4⟯ FourSphere) :
    ∃ A : EvaluationBall T J w pairedProfile, RimAvoidsSheet A := by
  let M := v '' closedRegion T R'
  let o := S.orientation.pull v.symm
  have i : M ≠ univ :=
    fun p => region_ne_univ (T := T) (Set.eq_univ_of_forall (fun x => (show v x ∈ M ↔ _ from
    (show Injective v from v.injective).mem_set_image).1 ((p.symm ▸ mem_univ _) : v x ∈ M)))
  obtain ⟨b, q⟩ := exists_ball_containing o ((compact_closedRegion T R' h').image v.continuous) i
  let a : EmbeddedBall S.orientation :=
    b.place v.symm.toPartialDiffeomorph (S.orientation.pull_preservesOrientation v.symm)
      (subset_univ _)
  have t : closedRegion T R' ⊆ a.inside := by
    unfold a; erw [EmbeddedBall.place_inside]; exact fun x p => ⟨_, q (mem_image_of_mem v p), v.symm_apply_apply _⟩
  let r := (PositiveDiffeomorph.refl S)
  obtain ⟨A, -, -, l⟩ := exists_ball_rimAvoidsSheet_of_encloses B (m := PositiveDiffeomorph.refl S) (b := a) PositiveDiffeomorph.isotopicIn_refl (by rintro _ ⟨x, h, rfl⟩; exact t ((closedSector_subset_closedRegion _ _) h)) (by
    apply Set.disjoint_left.mpr; intro x e p
    have w : (pairedProfile.torusSheet T).support = ((pairedProfile.torusSheet T).pushforward r.chart).support := by rw [FramedSubmanifold.pushforward_diff_support (pairedProfile.torusSheet T) r.f]; exact (Set.image_id _).symm
    exact Set.disjoint_right.mp a.inside_disj_boundary e (t ((openRegion_subset T _) ( (BoundaryLink.support_subset_openRegion (S := S) (T := T) (forgetPhase pairedProfile)) (w.symm ▸ p)))))
  exact ⟨A, l⟩

end MarkedBall

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

namespace MarkedBall
open Skein Skein.SeparatingCut Skein.CoreLoop
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling Skein.Sector.Meridian
  Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Arc
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.FramedTube
open Skein Skein.TubePlacement Skein.SectorGluing Skein.CoreLoop.ClosedEvaluation
  Skein.BallSplitting Skein.BallSplitting.Substitution
open Skein.Sector.Meridian.Transport.Bidegree CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open scoped Classical

variable {S : Ambient} {T V : FramedTube S.X} {J : Band}
  {w : closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi} {U : Arc}
  {t α : ℝ}

local notation "◇" => (SectorClosure.Degree.sectorAroundPi)
local notation "μ" => Tube.outerRadius_lt_tubeRadius
local notation "h'" => Tube.tubeRadius_lt_one
local notation "R'" => Tube.tubeRadius

structure SectorRelocation (T V : FramedTube S.X)
    (P : ComplementaryArc.Placement V U R' h' μ α t) where
  move : PositiveDiffeomorph S
  isotopy_supported : move.IsotopicIn (ClosedEvaluation.fullSlice S).piece.freeRegion
  relocate (a : Arc) : BoundaryTransport move (a.phasedSector T h' pairedProfile pairedProfile) (a.phasedSector V h' pairedProfile pairedProfile)
  move_torus : (pairedProfile.torusSheet T).pushforward move.chart = pairedProfile.torusSheet V
  subset_complement : (◇).extent ⊆ U.complement.interiorInterval
  compression : SectorCompression V U.complement R' (◇).lo (◇).hi (t-P.radius*α) (t+P.radius*α)

end MarkedBall

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix DirectSum Real Cap
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology TopologicalSpace
noncomputable section
namespace MarkedBall
open Skein Skein.SeparatingCut Skein.CoreLoop
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling Skein.Sector.Meridian
  Skein.Sector.Meridian.Arc
open Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Transport.Bidegree
  Skein.CoreLoop.ClosedEvaluation Skein.BallSplitting
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (pairedProfile emptyProfile semicircle)
open Skein.EulerShift Cap
open Skein Skein.SectorPlacement Skein.SectorPlacement.ComplementaryArc
  Skein.SectorPlacement.PairMotion Skein.SectorPlacement.PairMotion.Placement Skein.DiskChart
  Skein.BallPattern Skein.BallPattern.BallChart Aperture Aperture.PairTransport
open ApertureAlgebra Skein.FramedTube
open Skein.AnnularTrace WesternCollar
open ClosedSkein
open Skein.DiskReading
open MarkedSectors

local notation "q★" => PairTransport.tube
local notation "t★" => InsetTube.markedTube
-- Ensure same full stage through used atlases.
local notation "S₀" => ClosedSkein.region

abbrev EvaluationBall :=
  CapEvaluation.EvaluationBall (S := S₀) InsetTube.markedTube InsetTube.band ClosedSkein.band_fits
    pairedProfile

structure MeridianComparison where

  expandedArc : ExpandedArc ClosedSkein.Torus.markedCut
  arc : Arc
  complement_eq : arc.complement = expandedArc.toArc
  center : ℝ
  radius : ℝ
  interval_subset : Subinterval arc.complement center radius
  chartData : ScaledChart arc.complement axis center radius
  tubeData : Placement (S := S₀) q★ arc center radius
  enclosingBall : EnclosingBall tubeData
  relocation : SectorRelocation (S := S₀) t★ q★ (tubeData.complementaryPlacement interval_subset)
  move_eq : relocation.move = PairTransport.tubeMove

end MarkedBall

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix DirectSum Real Cap
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology TopologicalSpace Finsupp
noncomputable section
namespace MarkedBall
open Skein Skein.SeparatingCut Skein.CoreLoop
open ParallelCore Skein.Sector Skein.Sector.Region Skein.Sector.Region.Filling Skein.Sector.Meridian
  Skein.Sector.Meridian.Arc
open Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Transport.Bidegree
  Skein.CoreLoop.ClosedEvaluation Skein.BallSplitting
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (pairedProfile emptyProfile semicircle)
open Skein.EulerShift Cap
open ApertureAlgebra Skein.FramedTube
open Skein.AnnularTrace WesternCollar
open ClosedSkein
open Skein.DiskReading
open MarkedSectors MarkedSectors.BasisLabeling MarkedSectors.BasisLabeling.Generators

abbrev SectorPair := PairedProfileReading (S := region) InsetTube.markedTube

variable (u : MeridianComparison) (A B : MarkedBall.EvaluationBall)

def toSectorPair (p : BasisLabeling.BasisPair) : SectorPair :=
  ⟨p.val.complementReading, p.val.semicircleReading, p.val.localization, p.val.degree_zero⟩

def ballLabel (A : MarkedBall.EvaluationBall) (p : BasisLabeling.BasisPair) :=
  (toSectorPair p).ballLabel A

def vacuumMarkMap (A : MarkedBall.EvaluationBall) : ℂ × ℂ →ₗ[ℂ] Label A :=
  (LinearMap.id.smulRight ((2 : ℂ)⁻¹ • ballLabel A doubleVacuum)).coprod
    (LinearMap.id.smulRight (ballLabel A torus))

lemma attach_vacuumMarkMap (x : ℂ × ℂ) :
    insert A (vacuumMarkMap A x) = x.1 • ClosedSkein.vacuum + x.2 • ClosedSkein.marked := by
  have h (p : SectorPair) : insert A (p.ballLabel A) = closeCap p.cap :=
    evaluate_eq_closure (Khovanov.DiagramOperations.hasEulerShift Khovanov.SignedOperations.movieData) p.complementReading p.semicircleReading A _ p.degree_zero
  unfold vacuumMarkMap ballLabel
  rw [LinearMap.coprod_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
    map_add, map_smul, map_smul, map_smul, h, h]
  rw [show PairedProfileReading.cap (toSectorPair doubleVacuum) =
      (2 : ℂ) • emptyClass _ from Generators.cap_doubleVacuum,
    show PairedProfileReading.cap (toSectorPair torus) = pairedClass _ from Generators.cap_torus, map_smul, closeCap_empty_pair.1, closeCap_empty_pair.2]
  erw [inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)]; rfl

end MarkedBall

end

end OAI.Geometry.ExoticSphere
