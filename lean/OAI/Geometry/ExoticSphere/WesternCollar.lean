import OAI.Geometry.ExoticSphere.CapChart
import OAI.Geometry.ExoticSphere.HomotopyType
import OAI.Geometry.ExoticSphere.MarkedSeam

/-!
A smooth clipped height defines a separating cut inside the western collar. Base and fiber
coordinates fix the ambient orientation.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open _root_.Manifold Set Filter TopologicalSpace _root_.Topology Function
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice CapGluing Bars Bars.Attachment
open Skein Cap
noncomputable section
namespace WesternCollar

abbrev Boundary := West.Boundary

abbrev westernPiece := West.attachment.body

abbrev atlas := West.attachment.boundaryAtlas

scoped instance : ChartedSpace (Skein.Euclidean 3) Boundary := SmoothStructure.remodeled (𝓡 3) finrank_euclideanSpace_fin atlas
scoped instance : IsManifold (𝓡 3) ∞ Boundary := SmoothStructure.remodeled_manifold (𝓡 3) finrank_euclideanSpace_fin atlas

def changeModel : Diffeomorph atlas.I (𝓡 3) Boundary Boundary ∞ :=
  SmoothStructure.changeModelDiffeo (𝓡 3) finrank_euclideanSpace_fin atlas

open Bars.Exterior in
def inclusion : West.Space → CappedManifold := capGluing.i ∘ attachment.i

lemma isClosedEmbedding_inclusion : IsClosedEmbedding inclusion :=
  capGluing.pushout.closed_left.comp Exterior.attachment.pushout.closed_left

abbrev gluingRim := CapGluing.framedExterior Exterior.attachment

lemma isLocalDiffeomorph_interior :
    IsLocalDiffeomorph westernPiece.inner.domain.atlas.I (𝓡 4) ∞ (inclusion ∘
        westernPiece.inner.f) := by
 let f := Exterior.attachment.leftPatch.f
 have i : westernPiece.inner.domain.atlas.LocalDiffeo gluingRim.inner.domain.atlas f :=
   Exterior.attachment.seamAtlas.local_left
 have j :
     gluingRim.inner.domain.atlas.LocalDiffeo capGluing.atlas (capGluing.i ∘ gluingRim.inner.f) :=
   capGluing.compatible_atlas.red
 have k := SmoothStructure.LocalDiffeo.comp i j
 intro x
 exact (IsLocalDiffeomorphAt.comp _ _ ((k x).comp _ _ (capGluing.isLocalDiffeomorph_id _))
     (Cap.changeModel.isLocalDiffeomorph _))

lemma isOpenEmbedding_interior : IsOpenEmbedding (inclusion ∘ westernPiece.inner.f) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    isLocalDiffeomorph_interior.contMDiff.continuous (isClosedEmbedding_inclusion.injective.comp
      westernPiece.inner.open_emb.injective)
  intro U hU
  exact isLocalDiffeomorph_interior.isOpenMap U hU

abbrev interior := Set.range (inclusion ∘ westernPiece.inner.f)

abbrev closedCollar := inclusion ∘ westernPiece.collar.map

def openCollar : WesternCollar.Boundary × OpenUnit → CappedManifold :=
  fun (y, h) => closedCollar (y, toHalf h)

lemma isLocalDiffeomorph_openCollar :
    letI : ChartedSpace (atlas.prod unitIntervalAtlas).H (WesternCollar.Boundary × OpenUnit) :=
      (atlas.prod unitIntervalAtlas).charts
    IsLocalDiffeomorph (atlas.prod unitIntervalAtlas).I (𝓡 4) ∞ openCollar := by
  intro p
  rw [show openCollar = (inclusion ∘ westernPiece.inner.f) ∘ westernPiece.innerCollar from funext
      fun w => (congrArg inclusion (westernPiece.map_innerCollar w)).symm]
  exact (westernPiece.innerCollar_local p).comp _ _ (isLocalDiffeomorph_interior _)

lemma closedCollar_injective : Injective closedCollar :=
  isClosedEmbedding_inclusion.injective.comp westernPiece.collar.emb.injective

lemma openCollar_injective : Injective openCollar :=
  closedCollar_injective.comp (Function.Injective.prodMap Function.injective_id
      isOpenEmbedding_toHalf.injective)

lemma openCollar_mem_interior (p) : openCollar p ∈ interior :=
  ⟨westernPiece.innerCollar p, congrArg inclusion (westernPiece.map_innerCollar p)⟩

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

private lemma smoothClip_deep {u : ℝ} (h : 3/4 ≤ u) : smoothClip (5-10*u) = -(5/2) :=
  smoothClip_eq_min (by linarith)

private lemma smoothClip_shallow {u : ℝ} (h : u ≤ 1/4) : smoothClip (5-10*u) = 5/2 :=
  smoothClip_eq_max (by linarith)

def affineHeight (p : WesternCollar.Boundary × OpenUnit) : ℝ := 5 - 10*p.2.val

lemma contMDiff_affineHeight :
    letI : ChartedSpace (atlas.prod unitIntervalAtlas).H (WesternCollar.Boundary × OpenUnit) :=
      (atlas.prod unitIntervalAtlas).charts
    ContMDiff (atlas.prod unitIntervalAtlas).I 𝓘(ℝ, ℝ) ∞ affineHeight := by
  exact contMDiff_const.sub (contMDiff_const.mul (IsLocalDiffeomorph.contMDiff
        (localDiffeo_val 0 1)|>.comp (I := atlas.I.prod unitIntervalAtlas.I) contMDiff_snd))

open Classical in
def height (x : CappedManifold) : ℝ :=
  if h : x ∈ Set.range openCollar then smoothClip (affineHeight h.choose) else if x ∈
    interior then -(5/2) else 5/2

lemma height_openCollar (p : WesternCollar.Boundary × OpenUnit) :
    height (openCollar p) = smoothClip (affineHeight p) := by
  rw [height, dite_eq_left (mem_range_self p), openCollar_injective (mem_range_self p).choose_spec]

lemma height_mem (x : CappedManifold) : height x ∈ Set.Ioo (-3) 3 := by
  rw [height]; split_ifs with h; exact (smoothClip_bounds _).1; all_goals norm_num

private def innerDepth : Half := ⟨3/4, by norm_num⟩

private def outerDepth : Half := ⟨1/4, by norm_num⟩

private abbrev outerCollar : Set West.Space :=
  westernPiece.collar.map '' ((univ : Set WesternCollar.Boundary) ×ˢ Set.Iio outerDepth)

private lemma isOpen_outerCollar : IsOpen outerCollar :=
  westernPiece.collar.emb.isOpenMap _ (isOpen_univ.prod isOpen_Iio)

private lemma rim_subset_outerCollar : range westernPiece.collar.boundary ⊆ outerCollar := by
  rintro _ ⟨y, rfl⟩; exact ⟨(y, 0), ⟨trivial, (show (0 : ℝ) < 1/4 by norm_num)⟩, rfl⟩

private lemma eventually_height_eq_min (x : CappedManifold) (p : x ∈ interior)
    (q : x ∉ range openCollar) :
    height =ᶠ[𝓝 x] fun _ => -(5/2) := by
  rw [interior, Set.range_comp] at p
  have M : x ∈ (inclusion '' (westernPiece.collar.truncation innerDepth))ᶜ := by
    rintro ⟨y, ⟨⟨u, w⟩, _, rfl⟩, rfl⟩
    by_cases h : w = 0
    · subst w
      have j :=
        (westernPiece.mem_inner_iff (westernPiece.collar.map (u, 0))).1
          ((isClosedEmbedding_inclusion.injective.mem_set_image).1 p)
      exact j ⟨u, rfl⟩
    obtain ⟨k, rfl⟩ := Band.exists_toHalf h
    exact q ⟨(u, k), rfl⟩
  rw [← Set.range_comp] at p
  filter_upwards [isOpenEmbedding_interior.isOpen_range.mem_nhds p,
      (isClosedEmbedding_inclusion.isClosedMap _ (westernPiece.collar.isCompact_truncation
          innerDepth|>.isClosed)).isOpen_compl.mem_nhds M] with y h w
  by_cases k : y ∈ range openCollar
  · obtain ⟨⟨u, s⟩, rfl⟩ := k
    rw [height_openCollar]; apply smoothClip_deep
    exact lt_of_not_ge (show ¬toHalf s ≤ innerDepth from fun p => w (mem_image_of_mem inclusion
          ((westernPiece.collar.mem_truncation_iff ..).mpr p))) |>.le
  rw [height, dite_eq_right k, ite_eq_left h]

private lemma eventually_height_eq_max (x : CappedManifold) (p : x ∉ interior) :
    height =ᶠ[𝓝 x] fun _ => 5/2 := by
  have M : x ∈ (inclusion '' outerCollarᶜ)ᶜ := by
    rintro ⟨y, t, rfl⟩; apply p; rw [interior, Set.range_comp]
    exact mem_image_of_mem _ ((westernPiece.mem_inner_iff _).2
        (fun q => t (rim_subset_outerCollar q)))
  filter_upwards [(isClosedEmbedding_inclusion.isClosedMap _
        isOpen_outerCollar.isClosed_compl).isOpen_compl.mem_nhds M] with y u
  by_cases k : y ∈ interior
  · rw [interior, Set.range_comp] at k
    obtain ⟨w, m, rfl⟩ := k
    have Z : w ∈ outerCollar :=
      of_not_not fun s => u (mem_image_of_mem inclusion (show w ∈ _ from s))
    obtain ⟨⟨i, g⟩, p, rfl⟩ := Z
    obtain ⟨l, rfl⟩ :=
      Band.exists_toHalf (mt westernPiece.collar.mem_boundary_iff.mpr
          ((westernPiece.mem_inner_iff _).1 m))
    exact (height_openCollar (i, l)).trans (smoothClip_shallow
        (le_of_lt (show toHalf l < outerDepth from p.2)))
  rw [height, dite_eq_right (fun h => k (show y ∈ interior from by obtain ⟨s, rfl⟩ := h; exact openCollar_mem_interior s)), ite_eq_right k]

private lemma height_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height := by
  intro x; by_cases k : x ∈ range openCollar
  · obtain ⟨p, rfl⟩ := k; have i := isLocalDiffeomorph_openCollar p
    have h : ContMDiffAt (atlas.prod unitIntervalAtlas).I 𝓘(ℝ, ℝ) ∞ (height ∘ openCollar) p := by
      rw [show height ∘ openCollar = smoothClip ∘ affineHeight from funext height_openCollar]; exact (contDiff_smoothClip.contMDiff.comp contMDiff_affineHeight) p
    refine (ContMDiffAt.comp (g := height ∘ openCollar) (openCollar p)
        ((i.localInverse_left_inv i.localInverse_mem_target).symm ▸ h)
        i.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [i.localInverse_eventuallyEq_right] with x t; exact (congrArg height t).symm
  by_cases u : x ∈ interior
  · exact (contMDiffAt_const (c := -(5/2 : ℝ))).congr_of_eventuallyEq
      (eventually_height_eq_min x u k)
  exact (contMDiffAt_const (c := (5/2 : ℝ))).congr_of_eventuallyEq (eventually_height_eq_max x u)

open Skein.SeparatingCut (collarInterval Ambient)

open Classical in
def depth (t : ℝ) : OpenUnit := if h : t ∈ collarInterval then ⟨1/2-t/10, (by
 change -2<t ∧ t<2 at h; constructor <;> linarith)⟩ else ⟨1/2,by norm_num⟩

lemma depth_eq {t : ℝ} (h : t ∈ collarInterval) : (depth t).val = 1/2-t/10 := by
  rw [depth, dite_eq_left h]

def parametrize (p : ℝ × WesternCollar.Boundary) : CappedManifold := openCollar (p.2, depth p.1)

private lemma affineHeight_depth (p : ℝ × WesternCollar.Boundary) (h : p.1 ∈ collarInterval) :
    affineHeight (p.2, depth p.1) = p.1 := by
  rw [affineHeight, depth_eq h]; ring

lemma height_parametrize (p : ℝ × WesternCollar.Boundary) (h : p.1 ∈ collarInterval) :
    height (parametrize p) = p.1 := by
  rw [parametrize, height_openCollar, affineHeight_depth p h, (smoothClip_bounds p.1).2.2 h]

private lemma exists_coordinates {x : CappedManifold} (h : height x ∈ collarInterval) :
    ∃ p : ℝ × WesternCollar.Boundary, p.1 ∈ collarInterval ∧ parametrize p = x := by
  by_cases k : x ∈ range openCollar
  · obtain ⟨⟨y, s⟩, rfl⟩ := k
    have w : affineHeight (y, s) ∈ collarInterval := (smoothClip_bounds _).2.1.mp (by rw [height_openCollar] at h; exact h)
    refine ⟨(affineHeight (y, s), y), w, congrArg (fun t => openCollar (y, t)) (Subtype.ext ?_)⟩
    change (depth (affineHeight (y, s))).val = _; rw [depth_eq w, affineHeight]; ring
  rw [height, dite_eq_right k] at h; split at h <;> norm_num [collarInterval] at h

private lemma injOn_parametrize : InjOn parametrize (Prod.fst ⁻¹' collarInterval) := by
  intro a ha b hb h
  exact Prod.ext ((height_parametrize a ha).symm.trans ((congrArg height h).trans
        (height_parametrize b hb))) (Prod.mk.inj (openCollar_injective h)).1

scoped instance : Nonempty Boundary := ⟨CapChart.Edge25.boundaryPoint (1,1) (ClosedBand.into 0)⟩

open Classical in
def coordinates (x : CappedManifold) : ℝ × Boundary :=
  invFunOn parametrize (Prod.fst ⁻¹' collarInterval) x

private lemma coordinates_parametrize {p : ℝ × WesternCollar.Boundary} (h : p.1 ∈ collarInterval) :
    coordinates (parametrize p) = p :=
  injOn_parametrize.leftInvOn_invFunOn h

private lemma parametrize_coordinates {x : CappedManifold} (h : height x ∈ collarInterval) :
    parametrize (coordinates x) = x := by
 obtain ⟨p, k, rfl⟩ := exists_coordinates h; rw [coordinates_parametrize k]

lemma contMDiffAt_depth (t : ℝ) (h : t ∈ collarInterval) :
    ContMDiffAt realLine.I unitIntervalAtlas.I ∞ depth t := by
 apply SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val _ _ _) Subtype.val_injective
 apply (ContMDiffAt.congr_of_eventuallyEq (f := (fun t : ℝ => 1/2-t/10)) ?_ ?_)
 · exact (contDiff_const.sub (contDiff_id.div_const (10 : ℝ))).contMDiff.contMDiffAt
 exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) fun t ht => depth_eq ht

local instance : ChartedSpace (ℝ × Skein.Euclidean 3) (ℝ × WesternCollar.Boundary) := prodChartedSpace ℝ ℝ _ _
local notation "𝓑" => (modelWithCornersSelf ℝ (ℝ × Skein.Euclidean 3))
private lemma contMDiffAt_parametrize (p : ℝ×WesternCollar.Boundary) (h : p.1 ∈ collarInterval) :
    ContMDiffAt 𝓑 (𝓡 4) ∞ parametrize p := by
  have t :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (atlas.prod unitIntervalAtlas).I ∞
        (fun p : ℝ×WesternCollar.Boundary => (WesternCollar.changeModel.symm p.2, depth p.1)) p :=
    ContMDiffAt.prodMk
    (WesternCollar.changeModel.symm.contMDiff.contMDiffAt.comp p contMDiffAt_snd) ((contMDiffAt_depth _ h).comp p contMDiffAt_fst)
  have t' :
      ContMDiffAt 𝓑 (atlas.prod unitIntervalAtlas).I ∞ (fun p : ℝ×WesternCollar.Boundary => (p.2,
            depth p.1)) p := by
    rw [show (fun p : ℝ×WesternCollar.Boundary => (p.2, depth p.1)) =
        (fun p => (WesternCollar.changeModel.symm p.2, depth p.1)) from funext
        (fun x => Prod.ext (WesternCollar.changeModel.apply_symm_apply _).symm rfl)]
    rw [← modelWithCornersSelf_prod] at t; exact t
  exact ((isLocalDiffeomorph_openCollar _).contMDiffAt).comp p t'

private lemma contMDiffAt_coordinates (x : CappedManifold) (h : height x ∈ collarInterval) :
    ContMDiffAt (𝓡 4) 𝓑 ∞ coordinates x := by
  obtain ⟨p, k, rfl⟩ := exists_coordinates h; let x := parametrize p
  let r : (WesternCollar.Boundary × OpenUnit) := (p.2, depth p.1); let i := isLocalDiffeomorph_openCollar r
  let g (y : WesternCollar.Boundary×OpenUnit) := (affineHeight y, WesternCollar.changeModel y.1)
  change ContMDiffAt _ _ _ _ (openCollar r)
  have t : ContMDiffAt (atlas.prod unitIntervalAtlas).I 𝓑 ∞ g r := by
    have v :
        ContMDiffAt (atlas.prod unitIntervalAtlas).I ((modelWithCornersSelf ℝ ℝ).prod (𝓡 3)) ∞ g
          r :=
      contMDiff_affineHeight.contMDiffAt.prodMk (WesternCollar.changeModel.contMDiff.contMDiffAt.comp r contMDiffAt_fst)
    rw [← modelWithCornersSelf_prod] at v; exact v
  have he : g r = p := Prod.ext (affineHeight_depth p k) rfl
  have u : ∀ᶠ y in 𝓝 r, coordinates (openCollar y) = g y := by
    filter_upwards [t.continuousAt (continuous_fst (X := ℝ) (Y := WesternCollar.Boundary)|>.isOpen_preimage collarInterval isOpen_Ioo |>.mem_nhds (show g r ∈ _ from by rw [he]; exact k))] with y hy
    have i : parametrize (g y) = openCollar y := by
      apply congrArg openCollar; refine Prod.ext rfl (Subtype.ext ?_)
      change (depth (affineHeight y)).val = y.2.val; rw [depth_eq (show affineHeight y ∈ _ from hy), affineHeight]; ring
    rw [← i, coordinates_parametrize hy]
  have e := t.congr_of_eventuallyEq (show coordinates ∘ openCollar =ᶠ[𝓝 r] g from u)
  refine (ContMDiffAt.comp (g := coordinates ∘ openCollar) (openCollar r)
      ((i.localInverse_left_inv i.localInverse_mem_target).symm ▸ e)
      i.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [i.localInverse_eventuallyEq_right] with x t; exact (congrArg coordinates t).symm

open Classical in
def collar :
    Manifold.SmoothPartialEquiv (ℝ × Skein.Euclidean 3) AmbientSpace (ℝ × WesternCollar.Boundary)
      CappedManifold where
  toFun := parametrize
  invFun := coordinates
  source := Prod.fst ⁻¹' collarInterval
  target := height ⁻¹' collarInterval
  open_source := continuous_fst.isOpen_preimage _ isOpen_Ioo
  open_target := height_smooth.continuous.isOpen_preimage _ isOpen_Ioo
  map_source' p h := by rw [mem_preimage,height_parametrize p h]; exact h
  map_target' x h := by
    obtain ⟨p, w, rfl⟩ := exists_coordinates h; rw [coordinates_parametrize w]; exact w
  left_inv' _ h := coordinates_parametrize h
  right_inv' _ h := parametrize_coordinates h
  contMDiffOn_toFun _ h := (contMDiffAt_parametrize _ h).contMDiffWithinAt
  contMDiffOn_invFun _ h := (contMDiffAt_coordinates _ h).contMDiffWithinAt

-- Exact choice of full (rounded by moving *into* O) `Ambient`.
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)

def cut : Ambient where
 X := CappedManifold
 orientation := o
 Y := WesternCollar.Boundary
 height := height
 height_smooth := height_smooth
 bounds := height_mem
 collar := collar
 collar_source := rfl
 collar_target := rfl
 collar_height := height_parametrize
 ballData := H
 reparam_id := e

lemma height_of_depth (y : WesternCollar.Boundary) (h : OpenUnit) (t : ℝ) (ht : t ∈ collarInterval)
    (hy : 1/2-t/10 = h.val) :
    height (openCollar (y, h)) = t := by
 rw [height_openCollar, affineHeight]; rw [← hy, show 5-10*(1/2-t/10) = t by ring, (smoothClip_bounds t).2.2 ht]

lemma height_eq_affineHeight (p : WesternCollar.Boundary × OpenUnit)
    (h : height (openCollar p) ∈ collarInterval) :
    height (openCollar p) = affineHeight p := by
 rw [height_openCollar] at h; rw [height_openCollar, (smoothClip_bounds _).2.2 ((smoothClip_bounds _).2.1.mp h)]

lemma continuous_height : Continuous height := height_smooth.continuous

open scoped ContinuousMap in
lemma uses_sphere : Skein.SeparatingCut.PhaseLiftability (cut o e) := by
 apply Skein.SeparatingCut.PhaseLiftability.of_homotopySphere
 exact HomotopyType.nonempty_homotopyEquiv_sphere

end WesternCollar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open _root_.Manifold Set Filter TopologicalSpace _root_.Topology Function
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice CapGluing Bars Bars.Attachment
open Skein Cap
noncomputable section
namespace WesternCollar.Orientation
open Manifold.PuncturedBundle Manifold.Surface _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.HorizontalFace
  Manifold.Surface.RiemannSphere

abbrev BaseInterior := Lattice.corner.inner.domain.X

abbrev baseAtlas := Lattice.corner.inner.domain.atlas

def intoWest := West.attachment.leftPatch.f

def embedding : BaseInterior → CappedManifold := inclusion ∘ westernPiece.inner.f ∘ intoWest

lemma isLocalDiffeomorph_embedding : IsLocalDiffeomorph baseAtlas.I (𝓡 4) ∞ embedding :=
  fun x => IsLocalDiffeomorphAt.comp _ _
    (show baseAtlas.LocalDiffeoAt westernPiece.inner.domain.atlas intoWest
      x from West.attachment.seamAtlas.local_left _) (isLocalDiffeomorph_interior _)

abbrev half : OpenUnit := ⟨(1/2 : ℝ), by norm_num⟩

abbrev basepoint : BaseInterior :=
  Lattice.corner.innerCollar (vertical.innerCollar (HorizontalFace.parametrization.chart (Sum.inl 0)
        (1, 1), half), half)

private def realAndImaginaryParts : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
 toFun x := ![x.1.re, x.1.im, x.2.re, x.2.im]
 invFun y := (⟨y 0, y 1⟩, ⟨y 2, y 3⟩)
 left_inv x := rfl
 right_inv x := funext fun i=> by fin_cases i <;> rfl
 map_add' x y := funext fun i=> by fin_cases i <;> rfl
 map_smul' r x := funext fun i=> by fin_cases i <;> simp

def complexCoordinates (x : BaseInterior) : ℂ × ℂ :=
 let p := (Lattice.corner.inner.f x).val; (Pants.pants.planeCoord p.1, RiemannSphere.affineCoord p.2)

lemma isLocalDiffeomorphAt_complexCoordinates (x) :
    IsLocalDiffeomorphAt baseAtlas.I (modelWithCornersSelf ℝ (ℂ × ℂ)) ∞ complexCoordinates x := by
 let w := (Lattice.corner.inner.f x).val
 have i : baseAtlas.LocalDiffeoAt (planeStructure.prod planeStructure) complexCoordinates x := by
   let u := diskFamily.innerDomain CollarWidth.diskWidth
   let G := pantsBody.inner.domain.atlas.prod RiemannSphere.smoothStructure
   let z : (u : Type) := x
   have H : baseAtlas.LocalDiffeoAt G (Subtype.val : u → _) z :=
     SmoothStructure.localDiffeoAt_inclusion (A := G) u z
   have v : w.2 ≠ infty :=
     fun e => HorizontalFace.infinity_notMem w.1 (e ▸ (Lattice.corner.inner.f x).prop)
   exact H.comp (SmoothStructure.LocalDiffeoAt.prod (Pants.pants.localDiffeomorph_planeCoord
         Pants.infinity_notMem (z.val.1)) (RiemannSphere.localDiffeomorphAt_affineCoord _ v))
 change IsLocalDiffeomorphAt baseAtlas.I ((modelWithCornersSelf ℝ ℂ).prod
     (modelWithCornersSelf ℝ ℂ)) ∞ _ x at i
 rw [← modelWithCornersSelf_prod] at i; rw [← chartedSpaceSelf_prod (H := ℂ) (H' := ℂ)]; exact i

def realCoordinates : (ℂ × ℂ) ≃L[ℝ] AmbientSpace :=
  (realAndImaginaryParts.toContinuousLinearEquiv).trans (EuclideanSpace.equiv _ ℝ).symm

lemma isLocalDiffeomorphAt_realCoordinates (x : BaseInterior) :
    IsLocalDiffeomorphAt baseAtlas.I (𝓡 4) ∞ (realCoordinates ∘ complexCoordinates) x :=
  IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_complexCoordinates x)
    (realCoordinates.toDiffeomorph.isLocalDiffeomorph _)

def baseChart (x : BaseInterior) : Manifold.SmoothChart AmbientSpace CappedManifold :=
  (isLocalDiffeomorph_embedding x).localInverse.trans (isLocalDiffeomorphAt_realCoordinates
      x).choose

lemma mem_baseChart_source (x : BaseInterior) : embedding x ∈ (baseChart x).source :=
 ⟨(isLocalDiffeomorph_embedding x).localInverse_mem_source, by change (isLocalDiffeomorph_embedding x).localInverse (embedding x) ∈ (isLocalDiffeomorphAt_realCoordinates x).choose.source; rw [(isLocalDiffeomorph_embedding x).localInverse_left_inv (isLocalDiffeomorph_embedding x).localInverse_mem_target]; exact (isLocalDiffeomorphAt_realCoordinates x).choose_spec.1⟩

lemma baseChart_germ (x) :
    (baseChart x) ∘ embedding =ᶠ[𝓝 x] realCoordinates ∘ complexCoordinates := by
 have i := isLocalDiffeomorph_embedding x; filter_upwards [i.localInverse_eventuallyEq_left, (isLocalDiffeomorphAt_realCoordinates x).choose.open_source.mem_nhds (isLocalDiffeomorphAt_realCoordinates x).choose_spec.1] with y r u
 change (isLocalDiffeomorph_embedding x).localInverse (embedding y) = y at r
 change (isLocalDiffeomorphAt_realCoordinates x).choose
   ((isLocalDiffeomorph_embedding x).localInverse (embedding y)) = _
 rw [r]; exact ((isLocalDiffeomorphAt_realCoordinates x).choose_spec.2 u).symm

open Classical in
def induced : Manifold.ChartOrientation AmbientSpace CappedManifold :=
  if orientation.positive (baseChart basepoint) (embedding basepoint) then orientation else
    orientation.reverse

lemma positive_at_basepoint : induced.positive (baseChart basepoint) (embedding basepoint) := by
  unfold induced; split <;> assumption

end WesternCollar.Orientation

end

end OAI.Geometry.ExoticSphere
