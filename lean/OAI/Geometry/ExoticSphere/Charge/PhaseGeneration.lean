import OAI.Geometry.ExoticSphere.Annulus.VacuumSummand
import OAI.Geometry.ExoticSphere.CollarSlots.VertexGeneration
import OAI.Geometry.Skein.PerfectAction
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
Oppositely oriented parallel strands correct the phase and generate the degree-zero sector needed
for sewing.
-/

/-! ## The absolute weight of a wire on a single axis -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

variable {Y : Manifold.Collars.OrientedManifold 2} {w : Frame (VertexCharge.body Y).toOpenManifold}
variable {z : Y.X}

lemma transverse_axis (h : TangleCategory.support w = {x | x.2 = z}) (t : CompactFraming _ w)
    (q : Circle) (y : Y.X) (hy : (q, y) ∈ TangleCategory.support w) :
    Surjective (pullFrame Y.toOpenManifold (Prod.mk q) w y) := by
  obtain ⟨f, hf, n⟩ := t.frameRegularity (q, y)
  obtain ⟨s, df⟩ := n.self_of_nhds.2 hy
  have e : (fun r => f (r, y)) =ᶠ[𝓝 q] fun _ => 0 := by
    have c : Tendsto (fun r => (r, y)) (𝓝 q) (𝓝 (q, y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [c.eventually n] with r hr
    exact hr.1.mpr (by change (r, y) ∈ TangleCategory.support w; rw [h] at hy ⊢; exact hy)
  intro v
  obtain ⟨⟨a, b⟩, hab⟩ := s v
  have ha : w (q, y) (a, 0) = 0 := by
    erw [← df, ← hf.d_slice_left, d_congr e, d_const]; rfl
  refine ⟨b, ?_⟩
  change w (q, y) (derivAt Y.toOpenManifold ((Manifold.Surface.smoothCircle).prod Y.toOpenManifold)
      (Prod.mk q) y b) = _

  rw [d_slice_apply, ← zero_add (w (q, y) (0, b)), ← ha, ← map_add,
    show ((a,0) : _ × _) + (0,b) = (a,b) by simp]
  exact hab

lemma spot_axis (h : TangleCategory.support w = {x | x.2 = z}) (t : CompactFraming _ w)
    (q : Circle) :
    ∃ l, pullFrame Y.toOpenManifold (Prod.mk q) w = (VertexCharge.markedPoint z l).w := by
  let a := pullFrame Y.toOpenManifold (Prod.mk q) w z
  have hs := transverse_axis h t q z (by rw [h]; rfl)
  have bij : Bijective a :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := a.toLinearMap)
      (Y.atlas.dim.trans (TangleCategory.Euclidean 2).atlas.dim.symm)).mpr hs, hs⟩
  refine ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv, ?_⟩
  funext y
  by_cases hy : y = z
  · subst y; rw [VertexCharge.markedPoint_at]; rfl
  have off : w (q, y) = 0 := zero_of_off (w := w) (x := (q, y)) (by rw [h]; exact hy)
  rw [VertexCharge.markedPoint_off _ hy, pullFrame, off]
  rfl

lemma abs_axis {u : Frame VertexCharge.diskBundle.toOpenManifold} {z : VertexCharge.orientedOpenDisk.X}
    (h : TangleCategory.support u = {x | x.2 = z}) (t : CompactFraming _ u) :
    |OAI.Geometry.ExoticSphere.VertexCharge.diskBundleChargeClass (cohomologyClass _ u)| = 1 := by
  obtain ⟨l, e⟩ := spot_axis h t 1
  erw [VertexCharge.diskBundleChargeClass_slice 1, ← VertexCharge.charge_pull t
      (proper_slice (1 : Circle)) (fun _ => smoothAt_slice)
    (transverse_axis h t 1), e, VertexCharge.diskChargeClass_val, VertexCharge.markedPoint_degree VertexCharge.diskComplexPlane]
  split <;> simp

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.Sewing.PhaseGeneration
open PhasedTangles Collar

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

open Skein.EnhancedSewing Manifold.TorusGluing

open Annulus.ParallelCores.VacuumSummand

private lemma rotate (p : ℤ × ℤ) (hp : Primitive p) (n : ℤ) (hn : |n| = 1) :
    ∃ t : TorusMatrix, t.det = 1 ∧ transform t (n, 0) = p := by
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hn with rfl|rfl
  · exact hp.turn
  · obtain ⟨t, dt, h⟩ := hp.neg.turn
    refine ⟨t, dt, ?_⟩
    rw [show (-1, 0) = -firstSlope from rfl, move_neg, h, neg_neg]

private def parallelPair (t : TorusMatrix) {i} {w : Frame VertexCharge.diskBundle.toOpenManifold}
    (tw : CompactFraming _ w)
    (fits : (component i).CompatibleFrame w) : FramedLabel where
  toFramedSlope := Annulus.ParallelCores.VacuumSummand.loops t i
  frame := pushFrame (turnedEmbedding t) w
  tidy := tw.pushesFrame _
  fits := by rw [← turnedEmbedding_component]; exact fits.place _

private lemma pair_weight (t : TorusMatrix) {i} {w : Frame VertexCharge.diskBundle.toOpenManifold}
    (tw : CompactFraming _ w)
    (fits : (component i).CompatibleFrame w) :
    (parallelPair t tw fits).windingClass = transform t (VertexCharge.diskBundleChargeClass
        (cohomologyClass _ w), 0) := by
  rw [FramedLabel.windingClass]
  dsimp only [parallelPair]
  erw [(PushesFrame.canonical (turnedEmbedding t) _).cohomologyClass_eq tw,
      VertexCharge.push_comp_eq VertexCharge.cablePlacement.embedding (turn t).embedding rfl]

  exact (VertexCharge.torusBandChargeClass_turn_drum ..).trans (congrArg (transform t)
      (VertexCharge.torusBandChargeClass_cablePlacement _))

theorem realizes_primitive_phase {S : PhasedCategories} {D : CylinderOps}
    (k : AnnularWords.AnnularModelAt S D AnnularWords.models .lifted) : PrimitiveRealization S := by
  intro p hp
  obtain ⟨w, f, ⟨r⟩⟩ := exists_pairFrame_vacuumRetract k
  obtain ⟨a, b, ta, tb, fa, fb, e⟩ :=
    f.split (PhasedTangle.tidy (M := VertexCharge.diskBundle.withoutBoundary) w)
  obtain ⟨t, dt, h⟩ := rotate p hp _ (abs_axis (fa.supp.trans (component_s _)) ta)
  let x : PhasedTangles.PhasedTangle torusSlab :=
    (S.emptyBoundaryOps.one .lifted VertexCharge.diskBundle.withoutBoundary torusSlab
        (turnedEmbedding t)).obj w
  have lower : (parallelPair t ta fa).height.val = -1/2 := congrArg Subtype.val (loops_h dt 0)
  have upper : (parallelPair t tb fb).height.val = 1/2 := congrArg Subtype.val (loops_h dt 1)
  have eq : x.frame = (parallelPair t ta fa).frame + (parallelPair t tb fb).frame := by
    refine (carry_place (N := torusSlab) S (turnedEmbedding t) w).eq.trans ?_
    erw [e, pushesFrame_add]
    rfl
  have ret :=
    place_retract (N := torusSlab) (M := VertexCharge.diskBundle.withoutBoundary) S
      (turnedEmbedding t) w r
  refine ⟨x, _, _, ret, lower, upper, eq, ?_⟩
  rw [← (pair_weight t ta fa).trans h]
  exact hasWinding_nibs _ _ _ (by rw [lower]; norm_num) (by rw [upper]; norm_num) eq

end Charge.Sewing.PhaseGeneration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.Sewing.PhaseGeneration
open Decomposition PhasedTangles Skein.EnhancedSewing Skein.PhasedTangle CollarSlots

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {S : PhasedCategories}

theorem realizes_phase (F : Skein.TangleOperad.PerfectAction H S) (P : F.action.OperadLaws) :
    PhaseInvariance S where
  keeps {M N} op x y h := by
    let i := Skein.TangleOperad.Color.empty .lifted M
    let j := Skein.TangleOperad.Color.empty .lifted N
    obtain ⟨r⟩ := h
    let z := r.map (H.hull _).inclusionFunctor
    obtain ⟨ex⟩ := P.compatible_objects (fun _ => i) j op (fun _ => decoratedTangle x)
    obtain ⟨ey⟩ := P.compatible_objects (fun _ => i) j op (fun _ => decoratedTangle y)
    let t :
        (F.action.category i).Retract (F.action.objectOfTangle i (decoratedTangle x))
          (F.action.objectOfTangle i (decoratedTangle y)) := z
    exact ⟨CategoryTheory.BigradedDG.Morita.BundledCategory.Retract.lift
        (F := (H.hull _).inclusionFunctor) (H.hull _).fullyFaithful
      (ex.symm.retract.trans ((t.map (P.one i j op)).trans ey.retract))⟩
  like {M} x h := by
    apply CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift
      (F := (H.hull _).inclusionFunctor) (H.hull _).fullyFaithful
    exact P.compatible_paths (Skein.TangleOperad.Color.empty .lifted M)
      (fun t => decoratedTangle (x t)) h.family

theorem generates_actuals {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
    {D : CylinderOps} (W : SlotAtlas O)
    (F : Skein.TangleOperad.PerfectAction H S) (P : F.action.OperadLaws)
    (k : AnnularWords.AnnularModelAt S D AnnularWords.models .lifted) : GeneratedByRetracts S D W :=
  W.generatesByVertices (realizes_phase F P) (realizes_primitive_phase k) D

end Charge.Sewing.PhaseGeneration

end

end OAI.Geometry.ExoticSphere
