import OAI.Geometry.DifferentialTopology.OrientedGluing
import OAI.Geometry.DifferentialTopology.Surgery.FramedDiskCaps

/-!
Remove disjoint round disks from a sphere and prepare punctured square tori for gluing along
oriented annuli.
-/

/-! Scaled circles in ℂ. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

@[ext] structure DiskPatch where
  center : ℂ
  radius : ℝ
  pos : 0 < radius

namespace DiskPatch
variable (p q : DiskPatch)

def chart (u : ℂ) : ℂ := p.center+p.radius • u

@[fun_prop] lemma cont_chart : Continuous p.chart := by unfold chart;fun_prop

@[fun_prop] lemma smoothAt_chart (u : ℂ) : SmoothAt p.chart u := by unfold chart;fun_prop

lemma smoothAt_chart.ambientDerivRule (p : DiskPatch) (u v : ℂ) :
    ambientDeriv p.chart u v = p.radius • v := by
 unfold chart; simp [ambientDerivProc, tangentProj_euclidean]

def inverse : DiskPatch := ⟨-p.radius⁻¹ • p.center, p.radius⁻¹, inv_pos.mpr p.pos⟩

@[simp] lemma inverse_chart (z : ℂ) : p.inverse.chart (p.chart z) = z := by
 simp only [chart, inverse, smul_add, inv_smul_smul₀ p.pos.ne', neg_smul];abel

@[simp] lemma chart_inverse (z : ℂ) : p.chart (p.inverse.chart z) = z := by
 simp only [chart, inverse, smul_add, smul_inv_smul₀ p.pos.ne', smul_neg, neg_smul];abel

lemma inj : Injective p.chart :=
  (show LeftInverse p.inverse.chart p.chart from p.inverse_chart).injective

@[simp] lemma chart_zero : p.chart 0 = p.center := by simp [chart]

lemma smoothInverseAt (z) : SmoothInverseAt p.chart p.inverse.chart z :=
 ⟨⟨smoothAt_chart .., smoothAt_chart .., Eventually.of_forall p.inverse_chart⟩,
     Eventually.of_forall p.chart_inverse⟩

lemma isDiffeomorphism : IsDiffeomorphism p.chart :=
  ⟨fun _ => (p.smoothInverseAt _).regularAt, p.inj, fun _ => ⟨_, chart_inverse ..⟩⟩

lemma injectiveRegularOn (K) : InjectiveRegularOn p.chart K :=
  ⟨fun _ _ => p.isDiffeomorphism.regularAt _, p.inj.injOn⟩

@[simp] lemma chart_localSign (x) : localSign (.std ℂ) (.std ℂ) p.chart x = 1 := by
 rw[localSign_euclideanRetract (p.isDiffeomorphism.regularAt _), show ambientDeriv p.chart x =
     p.radius • (1 : ℂ→L[ℝ] ℂ)
    from ContinuousLinearMap.ext (smoothAt_chart.ambientDerivRule p x), detSign_scale p.pos]

def comp : DiskPatch :=
   ⟨p.chart q.center, p.radius*q.radius, mul_pos p.pos q.pos⟩

@[simp] lemma comp_chart : (p.comp q).chart = p.chart ∘ q.chart := by
 funext u; rw [comp_apply]
 simp only [comp, chart, smul_add, smul_smul, add_assoc]

lemma eq_of_chart {p q : DiskPatch} (e : p.chart = q.chart) : p = q := by
 have a:p.center=q.center:=by rw [←chart_zero,←chart_zero,e]
 apply DiskPatch.ext a
 have h := congrFun e 1
 simpa [chart, a] using h

@[simp] lemma comp_inverse : p.comp (p.inverse.comp q) = q := eq_of_chart (funext fun _ => by simp)

@[simp] lemma inverse_comp : p.inverse.comp (p.comp q) = q := eq_of_chart (funext fun _ => by simp)

lemma comp_inj : Injective p.comp :=
  (show LeftInverse p.inverse.comp p.comp from p.inverse_comp).injective

lemma mem_image {p : DiskPatch} {K : Set ℂ} {z} : z ∈ p.chart '' K ↔ p.inverse.chart z ∈ K := by
  constructor
  · rintro ⟨y, i, rfl⟩; rwa [inverse_chart]
  intro h; exact ⟨_, h, chart_inverse ..⟩

def doubleDisk : Set ℂ := p.chart '' complexDisk 2

lemma isCompact_doubleDisk : IsCompact p.doubleDisk := (isCompact_complexDisk _).image p.cont_chart

@[simp] lemma doubleDisk_comp : (p.comp q).doubleDisk = p.chart '' q.doubleDisk := by
  rw[doubleDisk, doubleDisk, comp_chart, image_comp]

lemma center_mem : p.center ∈ p.doubleDisk := ⟨0, by simp, chart_zero p⟩

lemma mem_image_disk {z : ℂ} (h : ‖z‖ ≤ 2) : p.chart z ∈ p.doubleDisk :=
  mem_image_of_mem _ (complexDisk_mem.mpr h)

def openDisk : Set ℂ := p.chart '' ball 0 1

def closedDisk : Set ℂ := p.chart '' closedUnitDisk

lemma closedDisk_coreExterior : p.closedDisk = p.openDisk∪ p.chart '' unitCircleSet := by
 have h : closedUnitDisk = ball 0 1 ∪ unitCircleSet := by
    ext; rw[mem_union, mem_unitCircleSet, mem_ball_zero_iff, mem_closedUnitDisk]
    exact le_iff_lt_or_eq
 rw[openDisk, closedDisk, h, image_union]

lemma closedDisk_doubleDisk : p.closedDisk ⊆ p.doubleDisk :=
  image_mono (fun _ h => complexDisk_mem.mpr ((mem_closedUnitDisk.mp h).trans one_le_two))

end DiskPatch

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev SphereModel := UnitSphere (Euclidean 3)

def complexSplit : OrthogonalSplit (Euclidean 3) ℂ ℝ :=
  orthogonalSplitOfFinrank (by simp[Euclidean])

def modelOrientation : Orientation SphereModel ℂ := outward complexSplit.lin

@[fun_prop] lemma continuous_invStereo : Continuous complexSplit.invStereo :=
  continuous_iff_continuousAt.2 fun _ => (complexSplit.smoothAt_invStereo _).cont

/-- Choose a possibly empty family of holes whose doubled disks are pairwise disjoint. -/
@[ext] structure PuncturedDisk where
  patches : Set DiskPatch
  finite : patches.Finite
  disjoint : patches.PairwiseDisjoint DiskPatch.doubleDisk
  inside : ∀ p ∈ patches, p.doubleDisk ⊆ ball 0 1

namespace PuncturedDisk
variable (C : PuncturedDisk) {p q : DiskPatch} {x y : ℂ}

instance : Finite C.patches := C.finite

def empty : PuncturedDisk := ⟨∅, finite_empty, by simp, by simp⟩

lemma eq_of_mem_doubleDisk (i : p ∈ C.patches) (j : q ∈ C.patches) (u : x ∈ p.doubleDisk)
    (v : x ∈ q.doubleDisk) :
    p = q :=
 C.disjoint.elim i j (fun h => disjoint_left.mp h u v)

lemma norm_lt_one {p : DiskPatch} (i : p ∈ C.patches) (u : y ∈ p.doubleDisk) : ‖y‖ < 1 :=
  mem_ball_zero_iff.mp (C.inside p i u)

def omitPatches (D : Set ℂ) : Set ℂ := (⋃p ∈ C.patches, p.chart '' D)ᶜ

lemma omitPatches_iff {D} : x ∈ C.omitPatches D ↔ ∀p ∈ C.patches, p.inverse.chart x ∉ D := by
 simp only [omitPatches, mem_compl_iff, mem_iUnion, DiskPatch.mem_image]; exact not_exists.trans (forall_congr' fun _ => not_exists)

lemma local_omitPatches {D} (h : D ⊆ complexDisk 2)
    (i : p ∈ C.patches) (u : ‖x‖ ≤ 2) : p.chart x ∈ C.omitPatches D ↔ x ∉ D := by
 rw [omitPatches_iff]
 refine ⟨fun r => by have := r _ i; rwa [DiskPatch.inverse_chart] at this, fun n q j a => ?_⟩
 cases C.eq_of_mem_doubleDisk i j (p.mem_image_disk u) (DiskPatch.mem_image.mpr (h a))
 rw [DiskPatch.inverse_chart] at a; exact n a

def omitSphericalPatches (D : Set ℂ) : Set SphereModel :=
  (complexSplit.invStereo '' (C.omitPatches D)ᶜ)ᶜ

lemma mem_sphericalExterior_iff {D} :
    complexSplit.invStereo x ∈ C.omitSphericalPatches D ↔ x ∈ C.omitPatches D := by
  simp [omitSphericalPatches, complexSplit.invStereo_inj.mem_set_image]

lemma omitSphericalPatches_pole (D) : complexSplit.negateRight.pole ∈ C.omitSphericalPatches D := by
 rintro ⟨x, _, e⟩
 exact complexSplit.invStereo_ne x e

/-- Open part of the base. -/
def openPlane := C.omitPatches (complexDisk (1/2))

def openSpherePart := C.omitSphericalPatches (complexDisk (1/2))

lemma isCompact_omitted : IsCompact C.openPlaneᶜ := by
 rw [openPlane, omitPatches, compl_compl]
 exact C.finite.isCompact_biUnion (fun p _ => (isCompact_complexDisk _).image p.cont_chart)

lemma open_OpenPlane : IsOpen C.openPlane := isClosed_compl_iff.mp C.isCompact_omitted.isClosed

lemma open_OpenSpherePart : IsOpen C.openSpherePart :=
  (C.isCompact_omitted.image continuous_invStereo).isClosed.isOpen_compl

lemma openPlane_beside (i : p ∈ C.patches) (u : ‖x‖ ≤ 2) :
    p.chart x ∈ C.openPlane ↔ 1/2 < ‖x‖ := by
 rw [openPlane, C.local_omitPatches _ i u, complexDisk_mem, not_le]
 exact closedBall_subset_closedBall (by norm_num)

/-- Core within the base. -/
def closedPlane := C.omitPatches (ball 0 1)

def closedSpherePart := C.omitSphericalPatches (ball 0 1)

lemma near_patch_iff (i : p ∈ C.patches) (u : ‖x‖ ≤ 2) :
    p.chart x ∈ C.closedPlane ↔ 1 ≤ ‖x‖ := by
 rw [closedPlane, C.local_omitPatches _ i u, mem_ball_zero_iff, not_lt]
 exact ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)

lemma mem_closedPlane : x ∈ C.closedPlane ↔ ∀p ∈ C.patches, 1 ≤ ‖p.inverse.chart x‖ := by
 simp [closedPlane, omitPatches_iff]

lemma closedPlane_subset : C.closedPlane ⊆ C.openPlane := by
 intro z w
 rw [openPlane, C.omitPatches_iff]
 intro p j
 apply complexDisk_mem.not.mpr
 linarith [C.mem_closedPlane.mp w p j]

lemma ClosedPlane_closed : IsClosed C.closedPlane :=
    (isOpen_biUnion (fun p _ => (p.injectiveRegularOn _).image isOpen_ball)).isClosed_compl

lemma isCompact_closedSpherePart : IsCompact C.closedSpherePart :=
    ((complexSplit.injectiveRegularOn_invStereo.mono (subset_univ _)).image
        C.ClosedPlane_closed.isOpen_compl).isClosed_compl.isCompact

@[simp] lemma mem_openSpherePart_iff :
    complexSplit.invStereo x ∈ C.openSpherePart ↔ x ∈ C.openPlane :=
  C.mem_sphericalExterior_iff

@[simp] lemma mem_closedSpherePart_iff :
    complexSplit.invStereo x ∈ C.closedSpherePart ↔ x ∈ C.closedPlane :=
  C.mem_sphericalExterior_iff

lemma closedSpherePart_subset : C.closedSpherePart ⊆ C.openSpherePart := compl_subset_compl.mpr
    (image_mono (compl_subset_compl.mpr C.closedPlane_subset))

lemma either (v : SphereModel) (d : v ∈ C.openSpherePart) :
     v ∈ C.closedSpherePart ∨ ∃p ∈ C.patches, ∃x : ℂ, 1/2 < ‖x‖ ∧ ‖x‖ < 1 ∧ v =
       complexSplit.invStereo (p.chart x) := by
 refine or_iff_not_imp_left.mpr fun h => ?_
 obtain ⟨z, g, rfl⟩ := notMem_compl_iff.mp h
 obtain ⟨p, i, x, m, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp g)
 rw [mem_ball_zero_iff] at m
 exact ⟨_, i, _, (C.openPlane_beside i (m.le.trans one_le_two)).mp (C.mem_openSpherePart_iff.mp d),
     m, rfl⟩

def planarRegion : Set ℂ := closedUnitDisk ∩ C.closedPlane

lemma isCompact_planarRegion : IsCompact C.planarRegion :=
  isCompact_closedUnitDisk.inter_right C.ClosedPlane_closed

lemma planarRegion_subset : C.planarRegion ⊆ C.openPlane := fun _ w => C.closedPlane_subset w.2

lemma near_unitCircleSet : C.closedPlane ∈ 𝓝ˢ (ball 0 1)ᶜ := by
 have k := C.finite.isCompact_biUnion (fun p _ => p.isCompact_doubleDisk)
 have u : (ball 0 1)ᶜ ⊆ (⋃p ∈ C.patches, p.doubleDisk)ᶜ := compl_subset_compl.mpr
     (iUnion₂_subset C.inside)
 refine mem_of_superset (k.isClosed.isOpen_compl.mem_nhdsSet.mpr u) ?_
 refine compl_subset_compl.mpr ?_
 exact iUnion₂_mono fun _ _ => image_mono (ball_subset_closedBall.trans
       (closedBall_subset_closedBall one_le_two))

lemma planarRegion_side : unitCircleSet ⊆ C.planarRegion := by
  intro x i
  refine ⟨mem_closedUnitDisk.mpr (mem_unitCircleSet.mp i).le,
      subset_of_mem_nhdsSet C.near_unitCircleSet ?_⟩
  simp[mem_unitCircleSet.mp i]

lemma patch_circle_mem (i : p ∈ C.patches) (w : x ∈ unitCircleSet) :
    p.chart x ∈ C.planarRegion := by
   have w := mem_unitCircleSet.mp w
   have d : ‖x‖ ≤ 2 := w.le.trans one_le_two
   exact ⟨mem_closedUnitDisk.mpr (C.norm_lt_one i (p.mem_image_disk d)).le,
       (C.near_patch_iff i d).mpr w.ge⟩

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev TwoTorus := UnitCircle × UnitCircle

/-- Coordinates measured in turns. -/
def torusParam (z : ℂ) : TwoTorus := (circleParam z.re, circleParam z.im)

@[fun_prop] lemma smoothAt_torusParam (x) : SmoothAt torusParam x := by unfold torusParam; fun_prop

@[fun_prop] lemma cont_torusParam : Continuous torusParam :=
  continuous_iff_continuousAt.mpr (fun _ => (smoothAt_torusParam _).cont)

lemma regularAt_torusParam (z : ℂ) : RegularAt torusParam z :=
  (RegularAt.lin Complex.equivRealProdCLM _).compWith (RegularAt.prodMap (regularAt_circleParam _)
      (regularAt_circleParam _))

def square : Set ℂ :=
 {z|z.re∈timeInterval ∧ z.im∈timeInterval}

def openSquare : Set ℂ :=
 {z|z.re∈Ioo (0:ℝ) 1 ∧ z.im∈Ioo (0:ℝ) 1}

def squareCenter : ℂ := (1+Complex.I)/2

/-- The torus puncture in square coordinates. -/
def centerPatch : DiskPatch := ⟨squareCenter, 1/64, by norm_num⟩

def torusPatch : ℂ→TwoTorus := torusParam ∘ centerPatch.chart

@[fun_prop] lemma smoothAt_torusPatch (x) : SmoothAt torusPatch x := by unfold torusPatch; fun_prop

@[fun_prop] lemma cont_torusPatch : Continuous torusPatch := by unfold torusPatch; fun_prop

lemma regularAt_torusPatch (x) : RegularAt torusPatch x :=
  (centerPatch.isDiffeomorphism.regularAt _).compWith (regularAt_torusParam _)

@[simp] lemma squareCenter_re : squareCenter.re = 1/2 := by simp[squareCenter]

@[simp] lemma squareCenter_im : squareCenter.im = 1/2 := by simp[squareCenter]

variable {x y : ℂ}

lemma middle_cylinderInclusion (i : ‖x‖ ≤ 2) :
    (centerPatch.chart x).re ∈ Icc (7/16 : ℝ) (9/16) ∧ (centerPatch.chart x).im ∈
      Icc (7/16 : ℝ) (9/16) := by
  simp [DiskPatch.chart, centerPatch]
  have a := abs_le.mp (Complex.abs_re_le_norm x)
  have b := abs_le.mp (Complex.abs_im_le_norm x)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma openSquare_subset : openSquare ⊆ square :=
  fun _ u => ⟨⟨u.1.1.le, u.1.2.le⟩, ⟨u.2.1.le, u.2.2.le⟩⟩

lemma in_square (i : ‖x‖ ≤ 2) : centerPatch.chart x ∈ openSquare := by
 obtain ⟨⟨_, _⟩, _, _⟩ := middle_cylinderInclusion i
 exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma circleParam_inner_ne {t : ℝ} (i : t ∈ Ioo (0 : ℝ) 1) : circleParam t ≠ 1 := by
 rw [←circleParam_zero]
 exact fun h => i.1.ne' ((circleParam_inj_Ico 0) (by simpa using And.intro i.1.le i.2) (by simp) h)

lemma torusParam_avoids_axes (i : x ∈ openSquare) : (torusParam x).1 ≠ 1 ∧ (torusParam x).2 ≠ 1 :=
 ⟨circleParam_inner_ne i.1, circleParam_inner_ne i.2⟩

lemma square_eq (i : x ∈ square) (j : y ∈ openSquare) (e : torusParam x = torusParam y) :
    x = y := by
 have h{a b} (p : a ∈ timeInterval)(q : b ∈ Ioo (0 : ℝ) 1) : circleParam a = circleParam b→a = b :=
    (circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith [p.1, p.2, q.1, q.2]))).mp
 exact Complex.ext (h i.1 j.1 (congrArg Prod.fst e)) (h i.2 j.2 (congrArg Prod.snd e))

lemma injectiveRegularOn_torusPatch : InjectiveRegularOn torusPatch (complexDisk 2) :=
 ⟨fun x _ => regularAt_torusPatch x, fun _ i _ j e => centerPatch.inj
    (square_eq (openSquare_subset (in_square (complexDisk_mem.mp i))) (in_square (complexDisk_mem.mp j)) e)⟩

lemma axes_avoid (h : ‖x‖ ≤ 2) : (torusPatch x).1 ≠ 1 ∧ (torusPatch x).2 ≠ 1 :=
  torusParam_avoids_axes (in_square h)

-- Parts of the torus.
def OpenPuncturedTorus : Set TwoTorus := (torusPatch '' complexDisk (1/2))ᶜ

def PuncturedTorus : Set TwoTorus := (torusPatch '' ball 0 1)ᶜ

lemma open_OpenPuncturedTorus : IsOpen OpenPuncturedTorus :=
  ((isCompact_complexDisk _).image cont_torusPatch).isClosed.isOpen_compl

lemma isCompact_puncturedTorus : IsCompact PuncturedTorus :=
   ((injectiveRegularOn_torusPatch.mono (ball_subset_closedBall.trans
           (closedBall_subset_closedBall one_le_two))).image
      isOpen_ball).isClosed_compl.isCompact

lemma puncturedTorus_sub : PuncturedTorus ⊆ OpenPuncturedTorus := compl_subset_compl.mpr
 (image_mono (closedBall_subset_ball (by norm_num : (1 : ℝ)/2 < 1)))

lemma puncturedTorus_torusPatch {x : ℂ} (i : ‖x‖ ≤ 2) :
    torusPatch x ∈ PuncturedTorus ↔ 1 ≤ ‖x‖ := by
 refine ⟨fun k => le_of_not_gt fun m => k (mem_image_of_mem _ (mem_ball_zero_iff.mpr m)), ?_⟩
 rintro k ⟨z, b, q⟩
 rw [mem_ball_zero_iff] at b
 cases injectiveRegularOn_torusPatch.inj (complexDisk_mem.mpr (b.le.trans one_le_two)) (complexDisk_mem.mpr i) q
 exact k.not_gt b

lemma open_torusPatch {x : ℂ} (i : ‖x‖ ≤ 2) : torusPatch x ∈ OpenPuncturedTorus ↔ 1/2 < ‖x‖ := by
 refine ⟨fun k => lt_of_not_ge fun m => k (mem_image_of_mem _ (complexDisk_mem.mpr m)), ?_⟩
 rintro k ⟨z, b, q⟩
 rw [complexDisk_mem] at b
 cases injectiveRegularOn_torusPatch.inj (complexDisk_mem.mpr (b.trans (by norm_num))) (complexDisk_mem.mpr i) q
 exact k.not_ge b

lemma neighborhood_puncturedTorus (j : TwoTorus) (h : j ∈ OpenPuncturedTorus) :
    j ∈ PuncturedTorus ∨ ∃x : ℂ, 1/2 < ‖x‖ ∧ ‖x‖ < 1 ∧ j = torusPatch x := by
 refine or_iff_not_imp_left.mpr fun k => ?_
 obtain ⟨x, m, rfl⟩ := notMem_compl_iff.mp k
 rw[mem_ball_zero_iff] at m
 exact ⟨x, (open_torusPatch (m.le.trans one_le_two)).mp h, m, rfl⟩

/-- Choose the orientation for which the annulus chart reverses orientation. -/
def torusOrientation : Orientation TwoTorus ℂ :=
 let b :=
   (circleOrientation.prod circleOrientation).rebase
     (invertible_invertible Complex.equivRealProdCLM)
 b.sign (-localSign (.std ℂ) b torusPatch 0)

@[simp] lemma localSign_torusPatch (x) : localSign (.std ℂ) torusOrientation torusPatch x = -1 := by
 let b :=
   (circleOrientation.prod circleOrientation).rebase
     (invertible_invertible Complex.equivRealProdCLM)
 rw [localSign_constant _ _ isPreconnected_univ (fun _ _ => regularAt_torusPatch _) (mem_univ x)
     (mem_univ 0)]
 rw [localSign_read _ (regularAt_torusPatch 0)]
 change -localSign (.std ℂ) b torusPatch 0*b.read _ _ = _
 rw[localSign_read b (regularAt_torusPatch 0), neg_mul, Int.units_mul_self]

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! The radial inversion seam. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def closedOverlapAnnulus:Set ℂ:={x|1/2≤‖x‖ ∧ ‖x‖≤2}

def openOverlapAnnulus:Set ℂ:={x|1/2<‖x‖ ∧ ‖x‖<2}

lemma isCompact_closedOverlapAnnulus : IsCompact closedOverlapAnnulus :=
 (isCompact_complexDisk 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    (fun _ k => complexDisk_mem.mpr k.2)

lemma open_openOverlapAnnulus : IsOpen openOverlapAnnulus :=
 (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma openOverlapAnnulus_closedOverlapAnnulus : openOverlapAnnulus ⊆ closedOverlapAnnulus :=
  fun _ i => ⟨i.1.le, i.2.le⟩

lemma closedOverlapAnnulus_ne {x}(i:x∈closedOverlapAnnulus):x≠0:=norm_ne_zero_iff.mp <|
    ((by norm_num : (0 : ℝ) < 1/2).trans_le i.1).ne'

lemma closedOverlapAnnulus_inversion {x} (i : x ∈ closedOverlapAnnulus) :
    inversion x ∈ closedOverlapAnnulus := by
 have h := norm_pos_iff.mpr (closedOverlapAnnulus_ne i)
 exact ⟨by rw[norm_inversion, le_inv_comm₀ (by norm_num) h]; linarith [i.2],
    by rw[norm_inversion, inv_le_comm₀ h (by norm_num)]; linarith [i.1]⟩

lemma openOverlapAnnulus_inversion {x} (i : x ∈ openOverlapAnnulus) :
    inversion x ∈ openOverlapAnnulus := by
 have h := norm_pos_iff.mpr (closedOverlapAnnulus_ne (openOverlapAnnulus_closedOverlapAnnulus i))
 exact ⟨by rw[norm_inversion,lt_inv_comm₀ (by norm_num) h]; linarith [i.2],
    by rw[norm_inversion,inv_lt_comm₀ h (by norm_num)];linarith [i.1]⟩

lemma overlap_openOverlapAnnulus {x : ℂ} (w : x ∈ closedOverlapAnnulus) (i : 1/2 < ‖x‖)
    (j : 1/2 < ‖inversion x‖) :
    x ∈ openOverlapAnnulus := by
 rw [norm_inversion, lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr (closedOverlapAnnulus_ne w))] at j
 exact ⟨i, by linarith⟩

lemma openOverlapAnnulus_unitCircleSet : unitCircleSet ⊆ openOverlapAnnulus := by
 intro x m
 exact ⟨by rw [mem_unitCircleSet.mp m]; norm_num, by rw[mem_unitCircleSet.mp m];norm_num⟩

lemma inversion_unitCircleSet {x : ℂ} (m : x ∈ unitCircleSet) : inversion x = x := by
  simp [inversion, mem_unitCircleSet.mp m]

lemma localSign_inversion {x : ℂ} (w : x ≠ 0) : localSign (.std ℂ) (.std ℂ) inversion x = -1 := by
 have e : complexSplit.negateRight.invStereo ∘ inversion=ᶠ[𝓝 x]complexSplit.invStereo :=
    (eventually_ne_nhds w).mono fun _ u => complexSplit.negateRight_invStereo u
 have a :=
   localSign_compWith (.std ℂ) (.std ℂ) modelOrientation (smoothInverseAt_inversion w).regularAt
     (complexSplit.negateRight.smoothInverseAt_invStereo _).regularAt
 rw[localSign_congr _ _ e, modelOrientation, complexSplit.localSign_invStereo,
     complexSplit.localSign_negateRight_invStereo] at a
 exact mul_right_cancel (a.symm.trans (Int.units_mul_self _).symm)

/-- Matching on the radial inversion seam. -/
def Seam (p : DiskPatch) (v : SphereModel) (h : TwoTorus) : Prop :=
   ∃x ∈ closedOverlapAnnulus, complexSplit.invStereo (p.chart x) = v ∧ torusPatch (inversion x) = h

lemma isCompact_seam (p): IsCompact {t : SphereModel × TwoTorus | Seam p t.1 t.2}:=by
 have i:{t : SphereModel × TwoTorus | Seam p t.1 t.2}=
    (fun x => (complexSplit.invStereo (p.chart x), torusPatch (inversion x))) '' closedOverlapAnnulus := by
   ext z; simp only [Seam, mem_ofPred_eq, mem_image, Prod.ext_iff]
 rw[i]
 exact isCompact_closedOverlapAnnulus.image_of_continuousOn (fun _ j =>
   (show SmoothAt (fun x=>(complexSplit.invStereo (p.chart x),torusPatch (inversion x))) _ by fun_prop (disch:=exact closedOverlapAnnulus_ne j)).cont.continuousWithinAt)

lemma chart_crossing_seam (p : DiskPatch) {x : ℂ} (w : x ∈ openOverlapAnnulus) :
   ∃f : SphereModel→TwoTorus, RegularAt f (complexSplit.invStereo (p.chart x)) ∧
     localSign modelOrientation torusOrientation f (complexSplit.invStereo (p.chart x)) = 1 ∧
      f (complexSplit.invStereo (p.chart x)) = torusPatch (inversion x) ∧
        ∀ᶠ v in 𝓝 (complexSplit.invStereo (p.chart x)), Seam p v (f v) := by
 let g := p.inverse.chart ∘ complexSplit.stereo
 let v := complexSplit.invStereo (p.chart x)
 have e:g v=x:=by simp [g,v]
 have j := (p.smoothInverseAt x).compWith (complexSplit.smoothInverseAt_invStereo (p.chart x))

 have a : RegularAt g v := j.flip.regularAt
 have b :=
   (smoothInverseAt_inversion (closedOverlapAnnulus_ne (openOverlapAnnulus_closedOverlapAnnulus
           w))).regularAt.compWith (regularAt_torusPatch _)
 have i : localSign modelOrientation (.std ℂ) g v = 1 :=
    (j.localSign_eq_inv (b:=.std ℂ) (c:=modelOrientation)).symm.trans <|
       (localSign_compWith _ (.std ℂ) _ (p.isDiffeomorphism.regularAt x) (complexSplit.smoothInverseAt_invStereo _).regularAt).trans <| by
          rw [p.chart_localSign, modelOrientation, complexSplit.localSign_invStereo, mul_one]
 refine ⟨(torusPatch∘inversion)∘g, a.compWith (e.symm ▸ b), ?_, ?_, ?_⟩
 · rw[localSign_compWith _ (.std ℂ) _ a (e.symm ▸ b), i, one_mul, e,
        localSign_compWith _ (.std ℂ) _ (smoothInverseAt_inversion (closedOverlapAnnulus_ne (openOverlapAnnulus_closedOverlapAnnulus w))).regularAt (regularAt_torusPatch _),
        localSign_torusPatch, localSign_inversion (closedOverlapAnnulus_ne (openOverlapAnnulus_closedOverlapAnnulus w))]
   simp
 · change torusPatch (inversion (g v)) = _
   rw[e]
 filter_upwards [j.right, a.smoothAt.cont.eventually (open_openOverlapAnnulus.eventually_mem
       (e.symm ▸ w))] with z t k
 exact ⟨_, openOverlapAnnulus_closedOverlapAnnulus k, t, rfl⟩

lemma PuncturedDisk.overlap_coords (C : PuncturedDisk) {p : DiskPatch} {v : SphereModel}
    {t : TwoTorus}
    (m : p ∈ C.patches)(a : v ∈ C.openSpherePart)(b : t ∈ OpenPuncturedTorus)
    (h : Seam p v t) :
    ∃x ∈ openOverlapAnnulus, complexSplit.invStereo (p.chart x) = v ∧ torusPatch (inversion x) =
      t := by
 obtain ⟨x, i, rfl, rfl⟩ := h
 exact ⟨x, overlap_openOverlapAnnulus i
    ((C.openPlane_beside m i.2).mp (C.mem_openSpherePart_iff.mp a))
    ((open_torusPatch (closedOverlapAnnulus_inversion i).2).mp b), rfl, rfl⟩

lemma PuncturedDisk.orientedOverlap (C : PuncturedDisk) {p : DiskPatch}
   (m : p ∈ C.patches) :
   Gluing.OrientedOverlap modelOrientation torusOrientation C.openSpherePart OpenPuncturedTorus
     (Seam p) where
 shift {_ _} a b h := by
   obtain ⟨x, n, rfl, rfl⟩ := C.overlap_coords m a b h
   exact chart_crossing_seam _ n
 gap {_ _} _ _ h := (isCompact_seam p).isClosed.compl_mem_nhds h

end

end OAI.Geometry.DifferentialTopology.Surgery
