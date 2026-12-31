module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Disk and overlap lemmas
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y] {i j k : Disk Y} {x : V 3} {p : Y} {r s : ℝ}

/-! ### Disks -/

def disk (i : Disk Y) (r : ℝ) : Set (V 3) :=
  Metric.ball (center i) (r * radius Y)

lemma target_small : (patch i).target ⊆ Metric.ball 0 (1 / 10) := by
  rw [target]
  exact Metric.ball_subset_closedBall.trans (small i)

lemma disk_open (i : Disk Y) (r) : IsOpen (disk i r) := Metric.isOpen_ball

lemma disk_closedDisk : disk i r ⊆ closedDisk i r := Metric.ball_subset_closedBall

lemma closedDisk_disk (h : r < s) : closedDisk i r ⊆ disk i s :=
  Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right h (radius_pos (Y := Y)))

lemma disk_mono (h : r ≤ s) : disk i r ⊆ disk i s :=
  Metric.ball_subset_ball (mul_le_mul_of_nonneg_right h (radius_pos (Y := Y)).le)

lemma disk_one (i : Disk Y) : disk i 1 = (patch i).target := by
  rw [disk, one_mul, target]

lemma disk_target (h : r ≤ 1) : disk i r ⊆ (patch i).target := by
  rw [← disk_one]
  exact disk_mono h

lemma disk_cube (h : r ≤ 1) : disk i r ⊆ Metric.ball 0 (2 / 5) :=
  (disk_target h).trans (target_small.trans (Metric.ball_subset_ball (by norm_num)))

lemma closedDisk_mono (h : r ≤ s) : closedDisk i r ⊆ closedDisk i s :=
  Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right h (radius_pos (Y := Y)).le)

lemma closedDisk_target (h : r < 1) : closedDisk i r ⊆ (patch i).target := by
  rw [← disk_one]
  exact closedDisk_disk h

lemma closedDisk_compact (i : Disk Y) (r) : IsCompact (closedDisk i r) :=
  isCompact_closedBall _ _

lemma target_closedDisk : (patch i).target ⊆ closedDisk i 1 := by
  rw [← disk_one]
  exact disk_closedDisk

lemma closedDisk_unique (hi : x ∈ closedDisk i 1) (hj : x ∈ closedDisk j 1) : i = j := by
  rw [closedDisk, one_mul, Metric.mem_closedBall] at hi hj
  by_contra h
  exact (sep h).not_ge ((dist_triangle _ x _).trans (by
    rw [two_mul, dist_comm (center i)]
    exact add_le_add hi hj))

lemma target_unique (hi : x ∈ (patch i).target) (hj : x ∈ (patch j).target) : i = j :=
  closedDisk_unique (target_closedDisk hi) (target_closedDisk hj)

lemma pref_mem (p : Y) : p ∈ (patch (pref p)).source := by
  rw [pref_eq]; exact Y.mem p

lemma pref_closedDisk (p : Y) : patch (pref p) p ∈ closedDisk (pref p) (1 / 4) := by
  rw [pref_eq, closedDisk, div_mul_eq_mul_div, one_mul]
  exact Metric.ball_subset_closedBall (pref_small p)

namespace Pack
open SmoothBranching.Extensions
open _root_.Filter SmoothBranching.Micro

lemma patch_det (h : p ∈ (patch i).source) :
    (jac Y (flat 3) (patch i) p).det = 1 := by
  rw [patch_eq] at *
  exact det _ _ h

/-! ### Crossings -/

def cross (i j : Disk Y) (x : V 3) : Prop :=
  x ∈ (patch i).target ∧ (patch i).symm x ∈ (patch j).source

def move (i j : Disk Y) : V 3 → V 3 := iso i j 1

def jmat (i j : Disk Y) : V 3 → Mat 3 3 := jacmat (move i j)

lemma move_cd (i j : Disk Y) : ContDiff ℝ ∞ (move i j) :=
  (iso_cd i j).comp (contDiff_const.prodMk contDiff_id)

lemma move_grid (i j : Disk Y) (x) (n) :
    move i j (x + grid n) = move i j x + grid n :=
  iso_grid ..

lemma move_cube (i j : Disk Y) :
    MapsTo (move i j) (Metric.ball 0 (2 / 5)) (Metric.ball 0 (2 / 5)) :=
  iso_cube ..

lemma move_self (i : Disk Y) (x) : move i i x = x := iso_self ..
lemma move_inv (i j : Disk Y) (x) : move j i (move i j x) = x := iso_inv ..

lemma cross.mem (h : cross i j x) : move i j x ∈ (patch j).target :=
  (iso_mem h.1).2 h.2

lemma cross_of (hi : x ∈ (patch i).target) (hj : move i j x ∈ (patch j).target) :
    cross i j x :=
  ⟨hi, (iso_mem hi).1 hj⟩

lemma cross.eq (h : cross i j x) : move i j x = patch j ((patch i).symm x) :=
  iso_eq h.1 h.2

lemma cross.symm_eq (h : cross i j x) :
    (patch j).symm (move i j x) = (patch i).symm x := by
  rw [h.eq, (patch j).left_inv h.2]

lemma cross.rev (h : cross i j x) : cross j i (move i j x) :=
  cross_of h.mem (by rw [move_inv]; exact h.1)

lemma cross_self (hi : x ∈ (patch i).target) : cross i i x :=
  ⟨hi, (patch i).map_target hi⟩

lemma cross.other (h : cross i j x) (g : cross i k x) : cross j k (move i j x) :=
  ⟨h.mem, by rw [h.symm_eq]; exact g.2⟩

lemma cross.trans (h : cross i j x) (g : cross j k (move i j x)) : cross i k x :=
  ⟨h.1, by rw [← h.symm_eq]; exact g.2⟩

lemma cross.comp (h : cross i j x) (g : cross i k x) :
    move j k (move i j x) = move i k x := by
  rw [(h.other g).eq, h.symm_eq, g.eq]

lemma cross.eventually (h : cross i j x) : ∀ᶠ y in 𝓝 x, cross i j y :=
  (eventually_mem_set.mpr ((patch i).open_target.mem_nhds h.1)).mp
    (((move_cd i j).continuous.continuousAt.eventually
      (eventually_mem_set.mpr ((patch j).open_target.mem_nhds h.mem))).mono
      (fun _ hj hi => cross_of hi hj))

lemma cross_patch (hi : p ∈ (patch i).source) (hj : p ∈ (patch j).source) :
    cross i j (patch i p) :=
  ⟨(patch i).map_source hi, by rw [(patch i).left_inv hi]; exact hj⟩

lemma move_patch (hi : p ∈ (patch i).source) (hj : p ∈ (patch j).source) :
    move i j (patch i p) = patch j p := by
  rw [(cross_patch hi hj).eq, (patch i).left_inv hi]

/-! ### Transition matrices -/

lemma jmat_cd (i j : Disk Y) : ContDiff ℝ ∞ (jmat i j) :=
  contDiff_iff_contDiffAt.mpr (fun _ => (move_cd i j).contDiffAt.jacmat (by simp))

lemma jmat_per (i j : Disk Y) : TPer (jmat i j) := by
  intro x n
  rw [jmat, jacmat_eq_jac, jac_flat, jac_flat, ← fderiv_comp_add_right]
  rw [show (fun y => move i j (y + grid n)) = (fun y => move i j y + grid n) from
    funext fun y => move_grid .., fderiv_add_const]

lemma jmat_self (i : Disk Y) (x) : jmat i i x = 1 := by
  rw [jmat, show move i i = id from funext (move_self i), jacmat_id]

lemma move_diff (i j : Disk Y) : Differentiable ℝ (move i j) :=
  (move_cd i j).differentiable (by simp)

lemma jmat_left_inv (i j : Disk Y) (x) :
    jmat j i (move i j x) * jmat i j x = 1 := by
  rw [jmat, jmat, ← jacmat_comp (move_diff j i _) (move_diff i j _),
    show move j i ∘ move i j = id from funext (move_inv i j), jacmat_id]

lemma jmat_inv (i j : Disk Y) (x) : (jmat i j x)⁻¹ = jmat j i (move i j x) :=
  Matrix.inv_eq_left_inv (jmat_left_inv ..)

lemma jmat_det_ne (i j : Disk Y) (x) : (jmat i j x).det ≠ 0 := by
  intro he
  have h := congrArg Matrix.det (jmat_left_inv i j x)
  rw [Matrix.det_mul, Matrix.det_one, he, mul_zero] at h
  exact zero_ne_one h

lemma cross.jmat_comp (h : cross i j x) (g : cross i k x) :
    jmat j k (move i j x) * jmat i j x = jmat i k x := by
  unfold jmat
  rw [← jacmat_comp (move_diff j k _) (move_diff i j _)]
  exact Filter.EventuallyEq.jacmat_eq ((h.eventually.and g.eventually).mono fun _ h => h.1.comp h.2)

lemma patch_isChart (i : Disk Y) : IsChart Y ∞ (patch i) := by
  rw [patch_eq]
  exact reg.isChart _

lemma jac_patch (hi : p ∈ (patch i).source) (hj : p ∈ (patch j).source) :
    jmat i j (patch i p) * jac Y (flat 3) (patch i) p = jac Y (flat 3) (patch j) p := by
  have hi' := ((patch_isChart i).cdAt hi).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
  rw [jmat, jacmat_eq_jac, ← jac_comp p
    (cdAt_flat_iff.mpr ((move_cd i j).contDiffAt.of_le (by simp))) hi']
  apply jac_congr
  exact (eventually_mem_set.mpr ((patch i).open_source.mem_nhds hi)).mp
    ((eventually_mem_set.mpr ((patch j).open_source.mem_nhds hj)).mono
      (fun _ hj hi => move_patch hi hj))

lemma cross.det (h : cross i j x) : (jmat i j x).det = 1 := by
  have hi := (patch i).map_target h.1
  have he := congrArg Matrix.det (jac_patch hi h.2)
  rwa [Matrix.det_mul, patch_det hi, patch_det h.2, (patch i).right_inv h.1, mul_one] at he

lemma cross.le (h : cross i j x) (v : V 3) :
    √(∑ k, ((jmat i j x)ᵀ *ᵥ v) k ^ 2) ≤ 1.01 * √(∑ k, (v k)^2) := by
  have e : move i j =ᶠ[𝓝 x] patch j ∘ (patch i).symm :=
    h.eventually.mono fun _ h => h.eq
  rw [jmat, e.jacmat_eq]
  exact change_le h.1 h.2 v

end Pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
