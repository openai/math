module

public import OAI.NumberTheory.Langlands.Cyc.Disk
public import OAI.NumberTheory.Langlands.BLine.HarmBasic

import OAI.NumberTheory.Langlands.Xi

/-! Disk coordinates and depth conventions. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open ArithmeticGeometry.Langlands

open AG
open BLine hiding Disk
open Filter Topology

variable (p : ℕ) [Fact p.Prime]

theorem one_lt_p : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
theorem ppos : 0 < (p : ℝ) := zero_lt_one.trans (one_lt_p p)
theorem psub : 0 < (p : ℝ)-1 := sub_pos.mpr (one_lt_p p)
theorem logpos : 0 < Real.log p := Real.log_pos (one_lt_p p)
theorem nat_psub : 0 < p-1 := Nat.sub_pos_of_lt (Nat.Prime.one_lt Fact.out)
theorem cast_psub : ((p-1 : ℕ) : ℝ) = p - 1 := by
  rw [Nat.cast_sub (Nat.Prime.one_lt Fact.out).le, Nat.cast_one]

theorem pRad_log (q : ℝ) : pRad p (q / Real.log p) = Real.exp (-q) := by
  rw [← Real.exp_log (pRad_pos p _), log_pRad, neg_mul,
    div_mul_cancel₀ _ (logpos p).ne']

theorem isOpen_disk : IsOpen (openDisk p) :=
  isOpen_lt (continuous_eval _) continuous_const

theorem isOpen_punct : IsOpen (punct p) :=
  (isOpen_lt continuous_const (continuous_eval _)).inter (isOpen_disk p)

theorem punct_subset_disk : punct p ⊆ openDisk p := fun _ h => h.2

variable {p} {z t : K p}

@[simp] theorem disk_zero : Disk (0 : K p) := by simp [Disk]

theorem Disk.norm_lt (h : Disk z) : ‖z‖ < 1 := h

theorem Good.disk (h : Good z) : Disk z := h.1

theorem Good.ne (h : Good z) : z ≠ 0 := h.2

theorem Good.norm_pos (h : Good z) : 0 < ‖z‖ := norm_pos_iff.mpr h.ne

@[simp] theorem pt_mem_disk : pt z ∈ openDisk p ↔ Disk z := by simp [openDisk, Disk]

@[simp] theorem pt_mem_punct : pt z ∈ punct p ↔ Good z := by
  simp [punct, Disk, Good, and_comm]

theorem Disk.mem (h : Disk z) : pt z ∈ openDisk p := pt_mem_disk.mpr h

theorem Good.mem (h : Good z) : pt z ∈ punct p := pt_mem_punct.mpr h

theorem Good.vpos (h : Good z) : 0 < v z :=
  mul_pos (psub p) (neg_pos.mpr (Real.log_neg h.norm_pos h.disk.norm_lt))

theorem Good.exp (h : Good z) : Real.exp (-v z) = ‖z‖ ^ (p-1) := by
  rw [← Real.exp_log (pow_pos h.norm_pos (p-1)), Real.log_pow, cast_psub, v, mul_neg, neg_neg]

theorem vpos_good (h : 0 < v z) : Good z := by
  rw [v, mul_pos_iff_of_pos_left (psub p), neg_pos] at h
  obtain hn : z ≠ 0 := by rintro rfl; simp at h
  exact ⟨lt_of_not_ge fun he => h.not_ge (Real.log_nonneg he), hn⟩

@[simp] theorem depth_pt : depth (pt z) = v z := by simp [depth, v]

variable {x : BLine (K p)}

theorem depth_pos (hx : x ∈ punct p) : 0 < depth x :=
  mul_pos (psub p) (neg_pos.mpr (Real.log_neg hx.1 hx.2))

theorem continuousAt_depth (hx : 0 < x 0) : ContinuousAt depth x :=
  continuousAt_const.mul (((continuous_eval _).continuousAt.log hx.ne').neg)

theorem harmAt_v (hx : 0 < x 0) : HarmAt x v := by
  unfold v
  simpa only [dist_zero_right] using
    ((harmAt_log_dist hx).neg.const_mul ((p : ℝ)-1))

theorem harmOn_v : HarmOn (punct p) v := fun _ hx => harmAt_v hx.1

theorem tendsto_v (hx : 0 < x 0) : Tendsto v x.cn (𝓝 (depth x)) := by
  simpa [Function.comp_def] using (continuousAt_depth hx).tendsto.comp (tendsto_pt_cn x)

theorem extend_v (hx : 0 < x 0) : extend v x = depth x :=
  extend_eq_of_tendsto (tendsto_v hx)

@[simp] theorem step_zero (z : K p) : step 0 z = z := by simp [step]

theorem step_add (m n : ℤ) (z : K p) : step (m+n) z = step m (step n z) := by
  rw [step, zpow_add]
  rfl

@[simp] theorem step_one (z : K p) : step 1 z = z ^ p := by
  rw [step, zpow_one]
  rfl

theorem v_step (n : ℤ) (z : K p) : v (step n z) = (p : ℝ) ^ n * v z := by
  have up (k : ℤ) : v (step (1+k) z) = p * v (step k z) := by
    rw [step_add, step_one, v, v, norm_pow, Real.log_pow]
    ring
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, up, ih, zpow_add₀ (ppos p).ne', zpow_one, mul_assoc]
  | pred k ih =>
    apply mul_left_cancel₀ (ppos p).ne'
    rw [← up, ← mul_assoc]
    nth_rw 1 [← zpow_one (p : ℝ)]
    rw [← zpow_add₀ (ppos p).ne', add_comm, sub_add_cancel, ih]

theorem Good.step (h : Good z) (n : ℤ) : Good (step n z) :=
  vpos_good (by rw [v_step]; exact mul_pos (zpow_pos (ppos p) _) h.vpos)

theorem Disk.step (h : Disk z) (n : ℤ) : Disk (step n z) := by
  obtain rfl | hn := eq_or_ne z 0
  · simp
  · exact (Good.step ⟨h, hn⟩ n).disk

variable (p)

@[simp] theorem v_base (k : ℤ) : v (base p k) = (p : ℝ)^k * Real.log p := by
  have e : ‖(Tilt.epsRoot p).val - 1‖ = pRad p (1/((p : ℝ)-1)) :=
    Tilt.depth_epsRoot_sub_one p
  rw [base, v_step, v, e, log_pRad, neg_mul, neg_neg,
    ← mul_assoc ((p : ℝ)-1), mul_one_div_cancel (psub p).ne', one_mul]

theorem good_base (k : ℤ) : Good (base p k) := vpos_good (by
  rw [v_base]
  exact mul_pos (zpow_pos (ppos p) _) (logpos p))

theorem step_base (k n : ℤ) : step n (base p k) = base p (n+k) :=
  (step_add ..).symm

theorem tendsto_v_base : Tendsto (fun k : ℤ => v (base p k)) atTop atTop := by
  simp only [v_base]
  refine Tendsto.atTop_mul_const (logpos p) (tendsto_atTop.2 fun b => ?_)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (one_lt_p p)
  filter_upwards [eventually_ge_atTop (n : ℤ)] with k hk
  exact hn.le.trans (by simpa using zpow_le_zpow_right₀ (one_lt_p p).le hk)

end OAI.NumberTheory.Langlands.Cyc
