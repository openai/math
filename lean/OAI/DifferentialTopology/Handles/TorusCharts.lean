module

public import OAI.DifferentialTopology.Handles.PuncturedSurface
public import OAI.DifferentialTopology.CircleOrientation

/-! Parametrization of the torus by two angular coordinates. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev twoTorus := unitCircle × unitCircle

/-- Angular coordinates in turns. -/
def torusParam (z : ℂ) : twoTorus := (circleParam z.re, circleParam z.im)
@[fun_prop] lemma smoothAt_torusParam (x) : SmoothAt torusParam x := by unfold torusParam; fun_prop
@[fun_prop] lemma continuous_torusParam : Continuous torusParam := continuous_iff_continuousAt.mpr (fun _ => (smoothAt_torusParam _).continuousAt)
lemma localDiffeoAt_torusParam (z : ℂ) : LocalDiffeoAt torusParam z :=
  (LocalDiffeoAt.lin Complex.equivRealProdCLM _).join (LocalDiffeoAt.prodMap (localDiffeoAt_circleParam _) (localDiffeoAt_circleParam _))

def square : Set ℂ :=
 {z|z.re ∈ timeInterval ∧ z.im ∈ timeInterval}

def openUnitSquare : Set ℂ :=
 {z|z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}

def squareCenter : ℂ := (1+Complex.I)/2

/-- The puncture in angular coordinates. -/
def punctureDisk : ScaledDisk := ⟨squareCenter, 1/64, by norm_num⟩

def diskInTorus : ℂ → twoTorus := torusParam ∘ punctureDisk.parametrize
@[fun_prop] lemma smoothAt_diskInTorus (x) : SmoothAt diskInTorus x := by unfold diskInTorus; fun_prop
@[fun_prop] lemma continuous_diskInTorus : Continuous diskInTorus := by unfold diskInTorus; fun_prop
lemma localDiffeoAt_diskInTorus (x) : LocalDiffeoAt diskInTorus x :=
    (punctureDisk.diffeo.localDiffeoAt _).join (localDiffeoAt_torusParam _)

@[simp] lemma squareCenter_re : squareCenter.re = 1/2 := by simp[squareCenter]
@[simp] lemma squareCenter_im : squareCenter.im = 1/2 := by simp[squareCenter]
@[simp] lemma punctureDisk_scale : punctureDisk.radius = 1/64 := rfl
@[simp] lemma punctureDisk_center : punctureDisk.center = squareCenter := rfl

variable {x y : ℂ}

lemma punctureDisk_coordinate_bounds (i :‖x‖ ≤ 2) :
    (punctureDisk.parametrize x).re ∈ Icc (7/16 : ℝ) (9/16) ∧ (punctureDisk.parametrize x).im ∈ Icc (7/16 : ℝ) (9/16) := by
  simp [ScaledDisk.parametrize]
  have a := abs_le.mp (Complex.abs_re_le_norm x)
  have b := abs_le.mp (Complex.abs_im_le_norm x)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma openUnitSquare_subset : openUnitSquare ⊆ square := fun _ u => ⟨⟨u.1.1.le, u.1.2.le⟩, ⟨u.2.1.le, u.2.2.le⟩⟩
lemma punctureDisk_mem_openUnitSquare (i :‖x‖ ≤ 2) : punctureDisk.parametrize x ∈ openUnitSquare := by
 obtain ⟨⟨_, _⟩, _, _⟩ := punctureDisk_coordinate_bounds i
 exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma circleParam_ne_one_of_interior {t : ℝ} (i : t ∈ Ioo (0 : ℝ) 1) : circleParam t ≠ 1 := by
 rw [←circleParam_zero]
 exact fun h => i.1.ne' ((circleParam_inj_Ico 0) (by simpa using And.intro i.1.le i.2) (by simp) h)

lemma torusParam_avoids_axes (i : x ∈ openUnitSquare) : (torusParam x).1 ≠ 1 ∧ (torusParam x).2 ≠ 1 :=
 ⟨circleParam_ne_one_of_interior i.1, circleParam_ne_one_of_interior i.2⟩

lemma torusParam_eq_of_interior (i : x ∈ square) (j : y ∈ openUnitSquare)
    (e : torusParam x = torusParam y) : x = y := by
 have h {a b} (p : a ∈ timeInterval) (q : b ∈ Ioo (0 : ℝ) 1) : circleParam a = circleParam b → a = b :=
    (circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith [p.1, p.2, q.1, q.2]))).mp
 exact Complex.ext (h i.1 j.1 (congrArg Prod.fst e)) (h i.2 j.2 (congrArg Prod.snd e))

lemma diffeoOn_diskInTorus : DiffeoOn diskInTorus (closedDisk 2) :=
 ⟨fun x _ => localDiffeoAt_diskInTorus x, fun _ i _ j e => punctureDisk.injective_parametrize
    (torusParam_eq_of_interior (openUnitSquare_subset (punctureDisk_mem_openUnitSquare (closedDisk_mem.mp i))) (punctureDisk_mem_openUnitSquare (closedDisk_mem.mp j)) e)⟩

lemma diskInTorus_avoids_axes (h :‖x‖ ≤ 2) : (diskInTorus x).1 ≠ 1 ∧ (diskInTorus x).2 ≠ 1 :=
    torusParam_avoids_axes (punctureDisk_mem_openUnitSquare h)

-- parts of the torus
def torusChartSource : Set twoTorus := (diskInTorus '' closedDisk (1/2))ᶜ
def puncturedTorus : Set twoTorus := (diskInTorus '' ball 0 1)ᶜ

lemma open_torusChartSource : IsOpen torusChartSource :=
    ((isCompact_closedDisk _).image continuous_diskInTorus).isClosed.isOpen_compl
lemma isCompact_puncturedTorus : IsCompact puncturedTorus :=
   ((diffeoOn_diskInTorus.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))).image
      isOpen_ball).isClosed_compl.isCompact

lemma puncturedTorus_subset_chart : puncturedTorus ⊆ torusChartSource := compl_subset_compl.mpr
 (image_mono (closedBall_subset_ball (by norm_num : (1 : ℝ)/2<1)))

lemma puncturedTorus_diskInTorus {x : ℂ} (i :‖x‖ ≤ 2) : diskInTorus x ∈ puncturedTorus ↔ 1 ≤‖x‖ := by
 refine ⟨fun k => le_of_not_gt fun m => k (mem_image_of_mem _ (mem_ball_zero_iff.mpr m)),?_⟩
 rintro k ⟨z, b, q⟩
 rw [mem_ball_zero_iff] at b
 cases diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr (b.le.trans one_le_two)) (closedDisk_mem.mpr i) q
 exact k.not_gt b

lemma open_diskInTorus {x : ℂ} (i :‖x‖ ≤ 2) : diskInTorus x ∈ torusChartSource ↔ 1/2<‖x‖ := by
 refine ⟨fun k => lt_of_not_ge fun m => k (mem_image_of_mem _ (closedDisk_mem.mpr m)),?_⟩
 rintro k ⟨z, b, q⟩
 rw [closedDisk_mem] at b
 cases diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr (b.trans (by norm_num))) (closedDisk_mem.mpr i) q
 exact k.not_ge b

lemma puncturedTorus_compactOpenNhds (j : twoTorus) (h : j ∈ torusChartSource) :
    j ∈ puncturedTorus ∨ ∃ x : ℂ, 1/2<‖x‖ ∧ ‖x‖<1 ∧ j = diskInTorus x := by
 refine or_iff_not_imp_left.mpr fun k =>?_
 obtain ⟨x, m, rfl⟩ := notMem_compl_iff.mp k
 rw[mem_ball_zero_iff] at m
 exact ⟨x, (open_diskInTorus (m.le.trans one_le_two)).mp h, m, rfl⟩

/-- Choose orientation so cut is negative. -/
def torusOrientation : Orientation twoTorus ℂ :=
 let b := (circleOrientation.prod circleOrientation).rebase (iso_iso Complex.equivRealProdCLM)
 b.sign (-orientationSign (.std ℂ) b diskInTorus 0)

@[simp] lemma orientationSign_diskInTorus (x) : orientationSign (.std ℂ) torusOrientation diskInTorus x = -1 := by
 let b := (circleOrientation.prod circleOrientation).rebase (iso_iso Complex.equivRealProdCLM)
 rw [orientationSign_constant_on _ _ isPreconnected_univ (fun _ _ => localDiffeoAt_diskInTorus _) (mem_univ x) (mem_univ 0)]
 rw [orientationSign_read _ (localDiffeoAt_diskInTorus 0)]
 change -orientationSign (.std ℂ) b diskInTorus 0*b.frameSign _ _ = _
 rw[orientationSign_read b (localDiffeoAt_diskInTorus 0), neg_mul, Int.units_mul_self]

end DifferentialTopology.Handles

end

end

end OAI
