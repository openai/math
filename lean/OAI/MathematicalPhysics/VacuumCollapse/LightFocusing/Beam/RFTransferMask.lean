module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDisk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Periodic masks

A mask `m : PM Y` is indexed by disks; `joined m` puts all fields in a
single torus (e.g., `joined (pcut Y)` represents the quadratic partition).

* `PMask.*`: basic lemmas including `joined_*`.
* `pad Y r s` is a mask of radius s, 1 through radius r.
* `pcut Y` is a mask of radius 1/2. See `pcut_square`, `pcut_d`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

open Filter
variable {i : Disk Y} {x : V 3} {r s : ℝ} {m : PM Y}

namespace PMask
variable (hm : PMask r m)
include hm

lemma mono (hrs : r ≤ s) : PMask s m :=
  ⟨hm.cd, hm.per, fun i => (hm.supp i).trans (orbit_mono hrs)⟩

lemma mem (hx : m i x ≠ 0) : x ∈ orbit i r :=
  hm.supp i (subset_closure hx)

lemma eq_zero (hx : x ∉ orbit i r) : m i x = 0 :=
  not_ne_iff.mp (mt hm.mem hx)

lemma diff (i) : Differentiable ℝ (m i) :=
  (hm.cd i).differentiable (by simp)

lemma joined_cd : ContDiff ℝ ∞ (joined m) :=
  ContDiff.sum fun i _ => hm.cd i

lemma joined_per : TPer (joined m) :=
  fun x k => Finset.sum_congr rfl fun i _ => hm.per i x k

lemma joined_eq (hr : r ≤ 1) (hx : x ∈ orbit i 1) : joined m x = m i x :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ hne =>
    hm.eq_zero fun h => hne (orbit_unique_of_le hr le_rfl h hx)

lemma joined_eventually (hr : r ≤ 1) (hx : x ∈ orbit i 1) :
    joined m =ᶠ[𝓝 x] m i :=
  (eventually_mem_set.mpr ((orbit_open i 1).mem_nhds hx)).mono fun _ => hm.joined_eq hr

lemma joined_supp : tsupport (joined m) ⊆ ⋃ i : Disk Y, orbit i r := by
  suffices h : tsupport (joined m) ⊆ ⋃ i, tsupport (m i) from
    h.trans (iUnion_mono hm.supp)
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
  intro x hx
  have : ∃ i, m i x ≠ 0 := by
    by_contra! h
    exact hx (Finset.sum_eq_zero fun i _ => h i)
  obtain ⟨i, hi⟩ := this
  exact mem_iUnion.mpr ⟨i, subset_closure hi⟩

lemma joined_mem (hx : joined m x ≠ 0) : ∃ i : Disk Y, x ∈ orbit i r :=
  mem_iUnion.mp (hm.joined_supp (subset_closure hx))

end PMask

/-! ## Making masks by periodization -/

section
variable {E : Type*} [NormedAddCommGroup E] {f : V 3 → E}

lemma compact_disk (hs : tsupport f ⊆ disk i r) : HasCompactSupport f :=
  (closedDisk_compact i r).of_isClosed_subset (isClosed_tsupport _) (hs.trans disk_closedDisk)

lemma tsupport_periodSum_disk (hs : tsupport f ⊆ disk i r) :
    tsupport (periodSum f) ⊆ orbit i r := by
  -- Same argument as Micro.ParaLocal.tsupport_periodSum
  intro x hx
  by_contra! h
  obtain ⟨S, hS⟩ := (eventuallyEq_periodSum (compact_disk hs) x).exists
  have he : ∀ᶠ y in 𝓝 x, ∀ k ∈ S, f (y + grid k) = 0 :=
    (eventually_all_finset S).mpr fun k _ =>
      (tendsto_id.add_const (grid k)).eventually
        (notMem_tsupport_iff_eventuallyEq.mp (fun ht => h ⟨k, hs ht⟩))
  refine notMem_tsupport_iff_eventuallyEq.mpr (hS.trans ?_) hx
  exact he.mono fun _ hy => Finset.sum_eq_zero hy

lemma periodSum_disk_cube (hs : tsupport f ⊆ disk i r) (hr : r ≤ 1)
    (hx : x ∈ Metric.ball 0 (2 / 5)) : periodSum f x = f x :=
  periodSum_eq_ball
    (subset_closure.trans (hs.trans ((disk_cube hr).trans Metric.ball_subset_closedBall)))
    ((Metric.mem_ball.mp hx).trans (by norm_num))

end

lemma pmask_periodSum (hc : ∀ i, ContDiff ℝ ∞ (m i)) (hs : ∀ i, tsupport (m i) ⊆ disk i r) :
    PMask r (fun i => periodSum (m i)) :=
  ⟨fun i => contDiff_periodSum (compact_disk (hs i)) (hc i),
    fun _ => tper_periodSum _, fun i => tsupport_periodSum_disk (hs i)⟩

/-! ## Padding -/

lemma exists_pad_disk (hrs : r < s) (i : Disk Y) :
    ∃ f : V 3 → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ disk i s ∧ EqOn f 1 (disk i r) := by
  have hρ := radius_pos (Y := Y)
  rcases le_or_gt r 0 with hr|hr
  · refine ⟨0, contDiff_const, by simp, fun x hx => ?_⟩
    exact False.elim ((Metric.mem_ball.mp hx).not_ge
      ((mul_nonpos_of_nonpos_of_nonneg hr hρ.le).trans dist_nonneg))
  obtain ⟨t, ht, ht'⟩ := exists_between hrs
  let f : ContDiffBump (center i) :=
    ⟨r * radius Y, t * radius Y, mul_pos hr hρ, mul_lt_mul_of_pos_right ht hρ⟩
  exact ⟨f, f.contDiff, f.tsupport_eq.subset.trans (closedDisk_disk ht'),
    fun _ hx => f.one_of_mem_closedBall (disk_closedDisk hx)⟩

lemma pad_spec (Y : Mfd 3) [Pack Y] (hrs : r < s) (hs : s ≤ 1) :
    PMask s (pad Y r s) ∧ ∀ i, EqOn (pad Y r s i) 1 (orbit i r) := by
  apply Classical.epsilon_spec (p := fun m : PM Y => PMask s m ∧ ∀ i, EqOn (m i) 1 (orbit i r))
  choose f hc hf he using exists_pad_disk (Y := Y) hrs
  refine ⟨_, pmask_periodSum hc hf, fun i x ⟨k, hk⟩ => ?_⟩
  exact ((tper_periodSum _ x k).symm.trans
    (periodSum_disk_cube (hf i) hs (disk_cube (hrs.le.trans hs) hk))).trans (he i hk)

lemma pmask_pad (Y : Mfd 3) [Pack Y] (hrs : r < s) (hs : s ≤ 1) :
    PMask s (pad Y r s) := (pad_spec Y hrs hs).1

lemma pad_eq (hrs : r < s) (hs : s ≤ 1) (hx : x ∈ orbit i r) :
    pad Y r s i x = 1 :=
  (pad_spec Y hrs hs).2 i hx

lemma joined_pad_eq (hrs : r < s) (hs : s ≤ 1) (hx : x ∈ orbit i r) :
    joined (pad Y r s) x = 1 :=
  ((pmask_pad Y hrs hs).joined_eq hs (orbit_mono (hrs.le.trans hs) hx)).trans (pad_eq hrs hs hx)

/-! ## The partition -/

lemma cut_disk (hx : x ∈ tsupport (cut Y)) :
    ∃ i : Disk Y, x ∈ disk i 0.5 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cut_supp hx)
  exact ⟨i, by rwa [disk, show 0.5 * radius Y = radius Y / 2 by ring]⟩

lemma pcut_raw_supp (i : Disk Y) :
    tsupport ((disk i 1).indicator (cut Y)) ⊆ disk i 0.5 := by
  rw [tsupport, support_indicator]
  intro x hx
  have hi : x ∈ closedDisk i 1 :=
    closure_minimal (inter_subset_left.trans disk_closedDisk) (closedDisk_compact i 1).isClosed hx
  obtain ⟨j, hj⟩ := cut_disk (closure_mono inter_subset_right hx)
  rw [closedDisk_unique hi (closedDisk_mono (by norm_num) (disk_closedDisk hj))]
  exact hj

lemma pcut_raw_cd (i : Disk Y) :
    ContDiff ℝ ∞ ((disk i 1).indicator (cut Y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ disk i 1
  · exact cut_cd.contDiffAt.congr_of_eventuallyEq
      ((eventually_mem_set.mpr ((disk_open i 1).mem_nhds hx)).mono fun _ h => indicator_of_mem h _)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (disk_mono (by norm_num) (pcut_raw_supp i h)))

lemma pmask_pcut (Y : Mfd 3) [Pack Y] : PMask 0.5 (pcut Y) :=
  pmask_periodSum pcut_raw_cd pcut_raw_supp

lemma pcut_cube (i : Disk Y) (hx : x ∈ Metric.ball 0 (2 / 5)) :
    pcut Y i x = (disk i 1).indicator (cut Y) x :=
  periodSum_disk_cube (pcut_raw_supp i) (by norm_num) hx

lemma pcut_target (hx : x ∈ (patch i).target) :
    pcut Y i x = cut Y x := by
  rw [← disk_one] at hx
  rw [pcut_cube i (disk_cube le_rfl hx), indicator_of_mem hx]

lemma pcut_pos (hx : x ∈ closedDisk i (1 / 3)) : 0 < pcut Y i x := by
  rw [pcut_target (closedDisk_target (by norm_num) hx)]
  rw [closedDisk, div_mul_eq_mul_div, one_mul] at hx
  exact cut_pos hx

lemma pcut_patch {p} (hp : p ∈ (patch i).source) :
    pcut Y i (patch i p) = win i p :=
  (pcut_target ((patch i).map_source hp)).trans (win_eq hp).symm

lemma pcut_move (hx : x ∈ (patch i).target) (j) :
    pcut Y j (move i j x) = win j ((patch i).symm x) := by
  by_cases h : (patch i).symm x ∈ (patch j).source
  · rw [cross.eq (i := i) (j := j) ⟨hx, h⟩]
    exact pcut_patch h
  · have hw : win j ((patch i).symm x) = 0 :=
      not_ne_iff.mp fun e => h (win_supp j (subset_closure e))
    rw [← disk_one] at hx
    rw [hw, pcut_cube j (move_cube i j (disk_cube le_rfl hx)), disk_one]
    exact indicator_of_notMem (fun hm => h (cross_of (disk_target le_rfl hx) hm).2) _

lemma pcut_square (hx : x ∈ orbit i 1) :
    ∑ j, pcut Y j (move i j x) ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := hx
  have he (j) := pcut_move (disk_target le_rfl hn) j
  simp only [move_grid, (pmask_pcut Y).per _ _ _] at he
  simp only [he, square]

lemma pcut_d (hx : x ∈ orbit i 1) (v : V 3) :
    ∑ j, pcut Y j (move i j x) *
      fderiv ℝ (pcut Y j) (move i j x) (jmat i j x *ᵥ v) = 0 := by
  let q (j) := pcut Y j ∘ move i j
  have hq (j) : DifferentiableAt ℝ (q j) x :=
    ((pmask_pcut Y).diff j _).comp x (move_diff i j x)
  have he : (fun y => ∑ j, q j y ^ 2) =ᶠ[𝓝 x] fun _ => 1 :=
    (eventually_mem_set.mpr ((orbit_open i 1).mem_nhds hx)).mono fun _ => pcut_square
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_sum (fun j _ => (hq j).fun_pow 2), sum_apply,
    fderiv_const_apply, zero_apply] at hd
  apply (mul_eq_zero_iff_left (show (2 : ℝ) ≠ 0 by norm_num)).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).trans hd
  intro j _
  rw [jmat, jacmat_mulVec, fderiv_fun_pow 2 (hq j)]
  dsimp only [q]
  rw [fderiv_comp x ((pmask_pcut Y).diff j _) (move_diff i j x)]
  norm_num [mul_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
