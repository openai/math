module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Disks and overlaps

Periodic versions of results in `Beam.PackAPI`, and cotangent maps.
* `disk_* orbit_*`: open disks, radius in units of pack radius; respectively
  without and with periodic translates. Use `orbit` with operators.
* `Overlap.*`: groupoid identities (on overlaps). Use `Overlap.lift`
  to work on a pair of disks.
* `jumpP_*`: cotangent lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix
open _root_.Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

variable {i j k : Disk Y} {x : V 3} {r s : ℝ}

/-! ## Disks -/

lemma disk_orbit : disk i r ⊆ orbit i r :=
  fun _ hx => ⟨0, by simpa only [grid_zero, add_zero]⟩

lemma target_orbit : (patch i).target ⊆ orbit i 1 := by
  rw [← disk_one]
  exact disk_orbit

lemma orbit_mono (h : r ≤ s) : orbit i r ⊆ orbit i s :=
  fun _ ⟨n, hx⟩ => ⟨n, disk_mono h hx⟩

lemma orbit_grid (n) : x + grid n ∈ orbit i r ↔ x ∈ orbit i r := by
  constructor
  · exact fun ⟨m, h⟩ => ⟨n + m, by simpa only [grid_add, ← add_assoc]⟩
  · exact fun ⟨m, h⟩ => ⟨-n + m, by simpa only [add_assoc, grid_add, grid_neg, add_neg_cancel_left]⟩

lemma orbit_open (i : Disk Y) (r) : IsOpen (orbit i r) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨n, hn⟩ =>
    Filter.mem_of_superset
      (((disk_open i r).preimage (continuous_id'.add_const (grid n))).mem_nhds hn)
      (fun _ h => ⟨n, h⟩)

lemma grid_cube_unique (hx : x ∈ Metric.ball 0 (2 / 5)) {n}
    (hn : x + grid n ∈ Metric.ball 0 (2 / 5)) : n = 0 := by
  by_contra h
  refine (one_le_norm_grid h).not_gt ?_
  rw [← dist_zero_right, ← dist_add_left x, add_zero]
  exact lt_of_le_of_lt (dist_triangle _ 0 _)
    ((add_lt_add (Metric.mem_ball.mp hn) (by rw [dist_comm]; exact Metric.mem_ball.mp hx)).trans (by norm_num))

lemma orbit_disk (hr : r ≤ 1) (hx : x ∈ Metric.ball 0 (2 / 5))
    (ho : x ∈ orbit i r) : x ∈ disk i r := by
  obtain ⟨n, hn⟩ := ho
  simpa only [grid_cube_unique hx (disk_cube hr hn), grid_zero, add_zero] using hn

lemma orbit_unique (hi : x ∈ orbit i 1) (hj : x ∈ orbit j 1) : i = j := by
  obtain ⟨n, hn⟩ := hi
  exact target_unique (disk_target le_rfl hn)
    (disk_target le_rfl (orbit_disk le_rfl (disk_cube le_rfl hn) ((orbit_grid n).mpr hj)))

lemma orbit_unique_of_le (hr : r ≤ 1) (hs : s ≤ 1) (hi : x ∈ orbit i r) (hj : x ∈ orbit j s) :
    i = j :=
  orbit_unique (orbit_mono hr hi) (orbit_mono hs hj)

/-! ## Overlaps -/

lemma overlap_disk (hi : x ∈ disk i r) (hj : move i j x ∈ disk j r) :
    Overlap i j r x := ⟨disk_orbit hi, disk_orbit hj⟩

lemma overlap_self (hi : x ∈ orbit i r) : Overlap i i r x := ⟨hi, by rwa [move_self]⟩

lemma overlap_grid (n) : Overlap i j r (x + grid n) ↔ Overlap i j r x := by
  simp only [Overlap, move_grid, orbit_grid]

lemma overlap_open (i j : Disk Y) (r) : IsOpen {x | Overlap i j r x} :=
  (orbit_open i r).inter ((orbit_open j r).preimage (move_cd i j).continuous)

namespace Overlap

variable (h : Overlap i j r x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, Overlap i j r y :=
  (overlap_open i j r).mem_nhds h

lemma mono (hrs : r ≤ s) : Overlap i j s x :=
  ⟨orbit_mono hrs h.1, orbit_mono hrs h.2⟩

lemma rev : Overlap j i r (move i j x) :=
  ⟨h.2, by rw [move_inv]; exact h.1⟩

lemma disk₂ (hr : r ≤ 1) (hi : x ∈ disk i r) : move i j x ∈ disk j r :=
  orbit_disk hr (move_cube i j (disk_cube hr hi)) h.2

lemma crossing (hr : r ≤ 1) (hi : x ∈ disk i r) : cross i j x :=
  cross_of (disk_target hr hi) (disk_target hr (h.disk₂ hr hi))

lemma lift (hr : r ≤ 1) :
    ∃ n, x + grid n ∈ disk i r ∧ move i j (x + grid n) ∈ disk j r ∧
      cross i j (x + grid n) := by
  obtain ⟨n, hn⟩ := h.1
  have hn' := (overlap_grid n).mpr h
  exact ⟨n, hn, hn'.disk₂ hr hn, hn'.crossing hr hn⟩

lemma comp (g : Overlap i k r x) (hr : r ≤ 1) :
    move j k (move i j x) = move i k x := by
  obtain ⟨n, hx, _, hc⟩ := h.lift hr
  simpa only [move_grid, add_left_inj] using hc.comp (((overlap_grid n).mpr g).crossing hr hx)

lemma other (g : Overlap i k r x) (hr : r ≤ 1) :
    Overlap j k r (move i j x) :=
  ⟨h.2, by rw [h.comp g hr]; exact g.2⟩

lemma trans (g : Overlap j k r (move i j x)) (hr : r ≤ 1) : Overlap i k r x := by
  simpa only [move_inv] using h.rev.other g hr

lemma jmat_comp (g : Overlap i k r x) (hr : r ≤ 1) :
    jmat j k (move i j x) * jmat i j x = jmat i k x := by
  obtain ⟨n, hx, _, hc⟩ := h.lift hr
  have e := hc.jmat_comp (((overlap_grid n).mpr g).crossing hr hx)
  rwa [move_grid, jmat_per j k, jmat_per i j, jmat_per i k] at e

lemma det (hr : r ≤ 1) : moveDet i j x = 1 := by
  obtain ⟨n, _, _, hc⟩ := h.lift hr
  rw [moveDet, ← jmat_per i j x n]
  exact hc.det

lemma le (hr : r ≤ 1) (v : V 3) :
    √(∑ k, ((jmat i j x)ᵀ *ᵥ v) k ^ 2) ≤ 1.01 * √(∑ k, (v k)^2) := by
  obtain ⟨n, _, _, hc⟩ := h.lift hr
  rw [← jmat_per i j x n]
  exact hc.le v

end Overlap

lemma moveDet_cd (i j : Disk Y) : ContDiff ℝ ∞ (moveDet i j) :=
  (jmat_cd i j).matrix_det

lemma moveDet_per (i j : Disk Y) : TPer (moveDet i j) :=
  fun _ _ => congrArg Matrix.det (jmat_per i j _ _)

/-! ## Cotangent lift -/

variable {z : PS 3}

@[simp]
lemma jumpP_fst (i j : Disk Y) (z : PS 3) : (jumpP i j z).1 = move i j z.1 := rfl

lemma jumpP_inv (i j : Disk Y) (z) : jumpP j i (jumpP i j z) = z := by
  simp [jumpP, move_inv, ← Matrix.transpose_mul, jmat_left_inv]

lemma jumpP_ne (i j : Disk Y) (hz : z.2 ≠ 0) : (jumpP i j z).2 ≠ 0 := by
  intro e
  apply hz
  rw [← jumpP_inv i j z]
  exact (congrArg _ e).trans (Matrix.mulVec_zero _)

lemma jumpP_smul (i j : Disk Y) (x ξ) (c : ℝ) :
    jumpP i j (x, c • ξ) = (move i j x, c • (jumpP i j (x, ξ)).2) := by
  simp only [jumpP, Matrix.mulVec_smul]

lemma Overlap.jumpP_le (h : Overlap i j r z.1) (hr : r ≤ 1) :
    √(∑ k, (jumpP i j z).2 k ^ 2) ≤ 1.01 * √(∑ k, z.2 k ^ 2) := h.rev.le hr z.2

lemma Overlap.jumpP_brk_le (h : Overlap i j r z.1) (hr : r ≤ 1) :
    brk (jumpP i j z).2 ≤ 1.01 * brk z.2 := by
  apply le_of_sq_le_sq _ (by exact mul_nonneg (by norm_num) (brk_pos _).le)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.jumpP_le hr) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hh
  rw [mul_pow, brk, brk, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
