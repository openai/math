import OAI.Geometry.ExoticSphere.CapModel
import OAI.Geometry.Skein.BoundaryGerm
import OAI.Geometry.Skein.SeparatingCut.Cutting

/-!
A smooth cutoff of the radial distance to an offset center provides a separating height function and
product collar inside the cap.
-/

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold ContDiff _root_.Topology
open _root_.Manifold Function Set _root_.Topology Filter Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut ExoticSphere Manifold.Gluing
open CapGluing ExoticSphere

noncomputable section
namespace Cap.Collar

private local instance dim : Fact (Module.finrank ℝ (Skein.Euclidean 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
abbrev Meridian := (Metric.sphere (0 : Skein.Euclidean 2) 1 : Type)

abbrev Boundary := Torus × Meridian

abbrev boundaryModel : SmoothStructure Collar.Boundary 3 where
  E := TorusModel × Skein.Euclidean 1
  H := ModelProd TorusModel (Skein.Euclidean 1)
  I := 𝓘(ℝ, TorusModel).prod (𝓡 1)
  dim := by simp [TorusModel,Skein.Euclidean,Module.finrank_prod]

scoped instance yCharts : ChartedSpace (Skein.Euclidean 3) Boundary := SmoothStructure.remodeled (𝓡 3) finrank_euclideanSpace_fin boundaryModel
scoped instance ySmooth : IsManifold (𝓡 3) ∞ Boundary := SmoothStructure.remodeled_manifold (𝓡 3) finrank_euclideanSpace_fin boundaryModel

def changeBoundaryModel : Diffeomorph boundaryModel.I (𝓡 3) Collar.Boundary Collar.Boundary ∞ :=
  SmoothStructure.changeModelDiffeo (𝓡 3) finrank_euclideanSpace_fin boundaryModel

lemma changeBoundaryModel_symm_apply (x : Collar.Boundary) : changeBoundaryModel.symm x = x := by
  exact changeBoundaryModel.apply_symm_apply x

private def upperBound (x : ℝ) := x + Real.smoothTransition (2*(x-2)) * (5/2-x)

private lemma contDiff_upperBound : ContDiff ℝ ∞ upperBound :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul (contDiff_const.sub contDiff_id))

private lemma upperBound_eq_self {x : ℝ} (h : x ≤ 2) : upperBound x = x := by
  unfold upperBound
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*(x-2) ≤ 0)]
  ring

private lemma upperBound_eq_max {x : ℝ} (h : 5/2 ≤ x) : upperBound x = 5/2 := by
  unfold upperBound
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*(x-2))]
  ring

private lemma upperBound_mem {x : ℝ} (h : 2 ≤ x) : 2 ≤ upperBound x ∧ upperBound x ≤ 5/2 := by
  by_cases e : 5/2 ≤ x
  · rw [upperBound_eq_max e]; norm_num
  · have a := Real.smoothTransition.nonneg (2*(x-2))
    have b := Real.smoothTransition.le_one (2*(x-2))
    unfold upperBound
    constructor
    · nlinarith [mul_nonneg a (show 0 ≤ 5/2-x by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 1-Real.smoothTransition (2*(x-2)) by linarith)
        (show 0 ≤ 5/2-x by linarith)]

private def smoothClip (x : ℝ) := -upperBound (-upperBound x)

private lemma contDiff_smoothClip : ContDiff ℝ ∞ smoothClip :=
  (contDiff_upperBound.comp contDiff_upperBound.neg).neg

private lemma smoothClip_bounds (x : ℝ) :
    smoothClip x ∈ Ioo (-3 : ℝ) 3 ∧ (smoothClip x ∈ SeparatingCut.collarInterval ↔ x ∈
        SeparatingCut.collarInterval) ∧
    (x ∈ SeparatingCut.collarInterval → smoothClip x = x) := by
  change (-3 < smoothClip x ∧ smoothClip x < 3) ∧ ((-2 < smoothClip x ∧ smoothClip x < 2) ↔ -2 < x ∧
      x < 2) ∧ _
  unfold smoothClip
  by_cases hi : 2 ≤ x
  · have b := upperBound_mem hi
    rw [upperBound_eq_self (by linarith : -upperBound x ≤ 2)]
    simp only [neg_neg]
    unfold SeparatingCut.collarInterval
    simp only [mem_Ioo]
    constructor <;> grind
  · rw [upperBound_eq_self (by linarith : x ≤ 2)]
    by_cases lo : x ≤ -2
    · have b := upperBound_mem (show 2 ≤ -x by linarith)
      unfold SeparatingCut.collarInterval
      simp only [mem_Ioo]
      constructor <;> grind
    · rw [upperBound_eq_self (by linarith : -x ≤ 2)]
      simp only [neg_neg]
      constructor <;> grind

private lemma smoothClip_eq_min {x : ℝ} (h : x ≤ -(5/2)) : smoothClip x = -(5/2) := by
  rw [smoothClip, upperBound_eq_self (by linarith : x ≤ 2), upperBound_eq_max
      (by linarith : 5/2 ≤ -x)]

private lemma smoothClip_eq_max {x : ℝ} (h : 5/2 ≤ x) : smoothClip x = 5/2 := by
  rw [smoothClip, upperBound_eq_max h, upperBound_eq_self (by norm_num : -(5/2 : ℝ) ≤ 2), neg_neg]

private def center : Skein.Euclidean 2 := EuclideanSpace.single 0 10

def depth (x : Skein.Euclidean 2) : ℝ := (‖x-center‖-10)/3

private lemma depth_cont : Continuous depth :=
  Continuous.div_const (Continuous.sub (Continuous.norm (continuous_id.sub continuous_const))
      continuous_const) _

def tubeHeight (x : TorusTube) := smoothClip (depth x.2)

open Classical in
def height (x : CappedManifold) :=
  if x ∈ tube.chart.target then tubeHeight (tube.chart.symm x) else 5/2

lemma height_on_target {x : CappedManifold} (h : x ∈ tube.chart.target) :
    height x = tubeHeight (tube.chart.symm x) := by
  rw [height, ite_eq_left h]

lemma height_chart (x : TorusTube) : height (tube.chart x) = smoothClip (depth x.2) := by
  rw [height_on_target (tube.chart.mem_target (tube_total ▸ mem_univ _)),
      tube.chart.symm_apply_apply (tube_total ▸ mem_univ _)]
  rfl

lemma bounded (x : CappedManifold) : height x ∈ Ioo (-3 : ℝ) 3 := by
  unfold height; split
  · exact (smoothClip_bounds _).1
  norm_num

private lemma smoothAt_depth (x : Skein.Euclidean 2) (h : x ≠ center) : ContDiffAt ℝ ∞ depth x :=
  (((contDiffAt_norm ℝ (sub_ne_zero.mpr h)).comp (f := fun y => y-center) x
        (contDiff_id.sub contDiff_const).contDiffAt).sub contDiffAt_const).div_const _

private lemma smooth_clip_depth : ContDiff ℝ ∞ (smoothClip∘depth) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases p : x = center
  · subst x
    refine (contDiffAt_const (c := -(5/2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [depth_cont.continuousAt.eventually (gt_mem_nhds
        (by norm_num [depth] : depth center < -(5/2)))] with y z
    exact smoothClip_eq_min z.le
  exact contDiff_smoothClip.contDiffAt.comp x (smoothAt_depth x p)

private lemma smooth_tubeHeight : ContMDiff 𝓘(ℝ, TubeModel) 𝓘(ℝ, ℝ) ∞ tubeHeight := by
  have e :
      ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (smoothClip ∘ depth ∘
          (Prod.snd : TorusTube→Skein.Euclidean 2)) :=
    smooth_clip_depth.contMDiff.comp contMDiff_snd
  rw [← modelWithCornersSelf_prod] at e; exact e

private abbrev strip : Set TorusTube := (univ : Set Torus) ×ˢ Metric.closedBall center 20

private lemma strip_compact : IsCompact (tube.chart '' strip) :=
  (isCompact_univ.prod (isCompact_closedBall ..)).image_of_continuousOn
  (tube.chart.continuousOn.mono (tube_total ▸ subset_univ _))

private lemma strip_subset_target : tube.chart '' strip ⊆ tube.chart.target :=
  image_subset_iff.mpr fun _ _ => tube.chart.map_source (tube_total ▸ mem_univ _)

private lemma strip_out {x : TorusTube} (h : x ∉ strip) : tubeHeight x = 5/2 := by
  have i : 20 < ‖x.2-center‖ := lt_of_not_ge fun t => h ⟨trivial, (show dist _ _ ≤ 20 from by rw [dist_eq_norm]; exact t)⟩
  apply smoothClip_eq_max; unfold depth; linarith

private lemma smooth_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height := by
  intro x; by_cases p : x ∈ tube.chart.target
  · exact (smooth_tubeHeight.contMDiffAt.comp _ (tube.chart.symm.contMDiffAt
          p)).congr_of_eventuallyEq
      (.mono (tube.chart.open_target.mem_nhds p) (fun y u => height_on_target u))
  refine (contMDiffAt_const (c := (5/2 : ℝ))).congr_of_eventuallyEq ?_; filter_upwards [
    strip_compact.isClosed.isOpen_compl.mem_nhds (show x ∈ (tube.chart '' strip)ᶜ from mt (@strip_subset_target x) p)] with y hy
  by_cases q : y ∈ tube.chart.target; swap
  · exact ite_eq_right q
  exact (height_on_target q).trans (strip_out (fun t => hy ⟨_, t, tube.chart.apply_symm_apply q⟩))

private def baseDirection : Meridian := ⟨EuclideanSpace.single 0 1, by simp⟩

open Classical in
private def dir (x : Skein.Euclidean 2) : Meridian :=
  if h : x = 0 then baseDirection else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

private lemma dir_apply {x : Skein.Euclidean 2} (h : x ≠ 0) : (dir x).val = ‖x‖⁻¹ • x := by
  unfold dir; rw [dite_eq_right h]

private lemma smoothAt_meridian {E : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {x : M} {f : M→Meridian}
    (h : ContMDiffAt 𝓘(ℝ, E) (𝓡 2) ∞ (fun y => (f y : Skein.Euclidean 2)) x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ f x := by
  rw [contMDiffAt_iff_target]
  let z := -(f x)
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton
    1 (ne_zero_of_mem_unit_sphere z)).repr
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt, ?_⟩
  open scoped RealInnerProductSpace in
  have hx : (innerSL ℝ (z : Skein.Euclidean 2) (f x : Skein.Euclidean 2)) ≠ 1 := by simp [z,coe_neg_sphere]; norm_num
  have ht :=
    (isClosed_eq (innerSL ℝ (z : Skein.Euclidean 2)).continuous
        (continuous_const (y := (1 : ℝ)))).isOpen_compl
  have hc :=
    (contDiffOn_stereoToFun (n := (⊤ : WithTop ENat)) (v := (z : Skein.Euclidean 2))).contDiffAt
    (ht.mem_nhds (show (f x : Skein.Euclidean 2) ∈ {y | innerSL ℝ (z : Skein.Euclidean 2) y = 1}ᶜ from hx))
  exact (((U.contDiff.contDiffAt.comp (f x : Skein.Euclidean 2) hc).of_le le_top).contMDiffAt.comp x
      h :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ ((U ∘ stereoToFun (z : Skein.Euclidean 2)) ∘ (fun y => (f y : Skein.Euclidean 2))) x)

private lemma dir_at {x : Skein.Euclidean 2} (h : x ≠ 0) : ContMDiffAt (𝓡 2) (𝓡 1) ∞ dir x := by
  apply smoothAt_meridian; rw [contMDiffAt_iff_contDiffAt]; refine (((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id).congr_of_eventuallyEq (Eventually.mono (isOpen_ne.mem_nhds h) fun _ p => dir_apply p)

local instance : ChartedSpace (ℝ× Skein.Euclidean 3) (ℝ× Collar.Boundary) := prodChartedSpace ℝ ℝ _ _

private def radius (t : ℝ) := 10+t*3

private lemma radius_pos (t : ℝ) (h : t ∈ collarInterval) : 0 < radius t := by
  have e := (show -2 < t from h.1); unfold radius; linarith

private def slab (x : ℝ × Collar.Boundary) : TorusTube := (x.2.1, radius x.1 • x.2.2.val + center)

private lemma depth_slab (p : ℝ × Collar.Boundary) (h : p.1 ∈ collarInterval) :
    depth (slab p).2 = p.1 := by
  change (‖radius _ • _+center-center‖-10)/3 = p.1
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos _ h), show ‖p.2.2.val‖ = 1 from (by simp), mul_one]; unfold radius; ring

private lemma smooth_slab : ContMDiff 𝓘(ℝ, ℝ×Skein.Euclidean 3) 𝓘(ℝ, TubeModel) ∞ slab := by
  let d (x : ℝ × Collar.Boundary) :=
    ( (changeBoundaryModel.symm x.2).1, radius x.1 • (changeBoundaryModel.symm x.2).2.val + center)
  have k :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) boundaryModel.I ∞ (fun x : ℝ ×
          Collar.Boundary => changeBoundaryModel.symm x.2) :=
    changeBoundaryModel.symm.contMDiff.comp contMDiff_snd
  have k1 :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 1) ∞ (fun x : ℝ ×
          Collar.Boundary => (changeBoundaryModel.symm x.2).2) :=
    contMDiff_snd.comp k
  have k2 :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, TorusModel) ∞ (fun x : ℝ ×
          Collar.Boundary => (changeBoundaryModel.symm x.2).1) :=
    contMDiff_fst.comp k
  have k3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ d :=
    k2.prodMk ((((show ContDiff ℝ ∞ radius from contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_fst).smul (contMDiff_coe_sphere.comp k1)).add contMDiff_const)
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at k3
  rwa [show slab = d from funext (fun x => by dsimp only [d, slab]; rw [changeBoundaryModel_symm_apply x.2])]

private def pull (x : TorusTube) : ℝ× Boundary := (depth x.2, (x.1, dir (x.2-center)))

private lemma pull_at (x : TorusTube) (h : depth x.2 ∈ collarInterval) :
    ContMDiffAt 𝓘(ℝ, TubeModel) 𝓘(ℝ, ℝ×Skein.Euclidean 3) ∞ pull x := by
  let d (x : TorusTube) := (depth x.2, changeBoundaryModel (x.1, dir (x.2-center)))
  have A := (show -2 < depth x.2 from h.1)
  have p : x.2≠center := fun e=> by rw [depth,e] at A; norm_num at A
  have i : ContMDiffAt (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓡 2) ∞ Prod.snd x := contMDiff_snd.contMDiffAt
  have j :
      ContMDiffAt (𝓘(ℝ, TorusModel).prod (𝓡 2)) boundaryModel.I ∞ (fun x :
          TorusTube => (x.1, dir (x.2-center))) x :=
    contMDiff_fst.contMDiffAt.prodMk ((dir_at (sub_ne_zero.mpr p)).comp x (f := fun z : TorusTube => z.2-center) (i.sub contMDiffAt_const))
  have k : ContMDiffAt (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ d x :=
    ((smoothAt_depth _ p).contMDiffAt.comp x i).prodMk (changeBoundaryModel.contMDiffAt.comp x j)
  rw [← modelWithCornersSelf_prod, ←modelWithCornersSelf_prod] at k
  rwa [show pull = d from funext fun x => rfl]

private def slice :
    Manifold.SmoothPartialEquiv (ℝ × Skein.Euclidean 3) TubeModel (ℝ × Collar.Boundary)
      TorusTube where
  toFun := slab
  invFun := pull
  source := Prod.fst ⁻¹' collarInterval
  target := (depth ∘ Prod.snd) ⁻¹' collarInterval
  map_source' _ h := (show depth _ ∈ collarInterval by rw [depth_slab _ h]; exact h)
  map_target' _ h := h
  left_inv' p h := Prod.ext (depth_slab p h) (Prod.ext rfl (by
    have hp : 0 < radius p.1 := radius_pos _ h
    have he : ‖(p.2.2.val : Skein.Euclidean 2)‖=1 := by simp
    apply Subtype.ext
    change (dir (radius p.1 • p.2.2.val+center-center)).val = _
    rw [add_sub_cancel_right, dir_apply (smul_ne_zero hp.ne' (norm_pos_iff.mp (by rw [he]; norm_num))), norm_smul,smul_smul,Real.norm_eq_abs, abs_of_pos hp,he,mul_one, inv_mul_cancel₀ hp.ne',one_smul]))
  right_inv' x h := by
    have i : depth x.2 ∈ collarInterval := h
    have n : x.2 ≠ center := fun p=> by rw [depth,p] at i; norm_num [collarInterval] at i
    refine Prod.ext rfl ?_
    change radius (depth x.2) • (dir (x.2-center)).val + center = x.2
    rw [dir_apply (sub_ne_zero.mpr n), smul_smul, show radius (depth x.2)=‖x.2-center‖ by unfold radius depth; ring,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr n)), one_smul, sub_add_cancel]
  open_source := isOpen_Ioo.preimage continuous_fst
  open_target := isOpen_Ioo.preimage (depth_cont.comp continuous_snd)
  contMDiffOn_toFun := smooth_slab.contMDiffOn
  contMDiffOn_invFun := fun x h => (pull_at x h).contMDiffWithinAt

variable {H : BallOperations} (i : Reparametrization.PreservesIdentity H)

def stage : Ambient where
 X := CappedManifold
 orientation := orientation
 Y := Collar.Boundary
 height := height
 height_smooth := smooth_height
 bounds := bounded
 collar := slice.trans tube.chart
 collar_source := by simp only [trans_source,tube_total,preimage_univ,inter_univ]; rfl
 collar_height z h := (height_chart _).trans ((smoothClip_bounds _).2.2 (slice.map_source h.1) |>.trans (depth_slab z h.1))
 ballData := H
 reparam_id := i
 collar_target := by
   rw [trans_target]; ext x
   constructor
   · intro h; rw [mem_preimage, height_on_target h.1]; exact (smoothClip_bounds _).2.1.mpr h.2
   intro h
   by_cases p : x ∈ tube.chart.target
   · refine ⟨p, ?_⟩
     change height x ∈ collarInterval at h
     rw [height_on_target p] at h
     exact (smoothClip_bounds _).2.1.mp h
   change height x ∈ collarInterval at h
   rw [height, ite_eq_right p] at h
   norm_num [collarInterval] at h

end Cap.Collar

end

end OAI.Geometry.ExoticSphere
