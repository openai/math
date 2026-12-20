module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Guard
public import OAI.NumberTheory.HeckeWeil.Prism.KernelAPI

/-!
# Kernel density scale relations and bounds
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T

variable {r s : ℝ} {q : ℕ}

theorem star_nonneg (r : ℝ) : 0 ≤ starBeta r := by
  unfold starBeta
  positivity

/-- Guard formula. -/
theorem scaled_zero (s r : ℝ) :
    scaled 0 s r = starBeta r * guard (s * r / 2) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [scaled]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [scaled, hs, starBeta]
  rw [scaled, ite_eq_right hs, beta_unlimited, fullBeta, starBeta, guard_ne (by simp [hs, hr])]
  field_simp; norm_num

@[simp] theorem scaled_unit (q r) : scaled q 1 r = beta q r := by simp [scaled]

theorem split {q : ℕ} (hq : 0 < q) (hs : s ≠ 0) (r) :
    scaled q s r + scaled 0 (q * s) r = scaled 0 s r := by
  have : (q : ℝ) ≠ 0 := by positivity
  simp [scaled, hs, this, beta, mul_assoc]
  ring

theorem scaled_nonneg (q s r) : 0 ≤ scaled q s r := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [scaled, star_nonneg]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [scaled_zero]
    exact mul_nonneg (star_nonneg _) (guard_pos _).le
  have h : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [eq_sub_of_add_eq (split hq hs r)]
  rw [scaled_zero, scaled_zero, ← mul_sub]
  refine mul_nonneg (star_nonneg _) (sub_nonneg.mpr ?_)
  rw [show q * s * r / 2 = q * (s * r / 2) by ring, ← guard_abs, ← guard_abs (s * r / 2)]
  exact guard_anti (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) (by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) h)

theorem beta_nonneg (q r) : 0 ≤ beta q r := by simpa using scaled_nonneg q 1 r

theorem scaled_le_full (q s r) : scaled q s r ≤ scaled 0 s r := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [scaled]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact le_rfl
  rw [← split hq hs r]
  exact le_add_of_nonneg_right (scaled_nonneg ..)

theorem scaled_le_starBeta (q s r) : scaled q s r ≤ starBeta r := by
  refine (scaled_le_full q s r).trans ?_
  rw [scaled_zero]
  exact mul_le_of_le_one_right (star_nonneg _) (guard_le _)

theorem scaled_tail (q) (hs : 0 < s) (hr : 0 < r) :
    s * scaled q s r ≤ 16 / (π * r ^ 5) := by
  refine (mul_le_mul_of_nonneg_left (scaled_le_full q s r) hs.le).trans ?_
  rw [scaled_zero, starBeta]
  have : 0 ≤ s * r / 2 := by positivity
  field_simp
  linear_combination 2 * guard_tail this

/-- Capped density bounded via fourth-order guard bound. -/
theorem scaled_bound (hq : 0 < q) (hs : 0 < s) (hr : 0 ≤ r) :
    scaled q s r ≤ (q * s) ^ 4 / (64 * π) := by
  rcases hr.eq_or_lt with rfl | hr
  · exact le_trans (b := 0) (by simp [scaled, hs.ne']) (by positivity)
  rw [eq_sub_of_add_eq (split hq hs.ne' r), scaled_zero, scaled_zero, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    ((sub_le_sub (guard_le _) le_rfl).trans (guard_lo _)) (star_nonneg _)).trans ?_
  apply le_of_eq
  unfold starBeta
  field_simp
  norm_num

theorem scaled_anti (s) : AntitoneOn (scaled 0 s) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) h
  rw [scaled_zero, scaled_zero, ← guard_abs, ← guard_abs (s * x / 2)]
  refine mul_le_mul ?_ (guard_anti (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) ?_)
    (guard_pos _).le (star_nonneg _)
  · unfold starBeta; gcongr
  · rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hy]
    gcongr

theorem scaled_cont_full : ContinuousOn (fun p : ℝ × ℝ => scaled 0 p.1 p.2) {p | 0 < p.2} := by
  simp_rw [scaled_zero, starBeta]
  fun_prop (disch := try intro p (hp : 0 < p.2); positivity)

theorem scaled_cont (q s) : ContinuousOn (scaled q s) (Ioi 0) := by
  have h (s) : ContinuousOn (scaled 0 s) (Ioi 0) :=
    scaled_cont_full.comp (continuousOn_const.prodMk (continuousOn_id' _)) (fun _ h => h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact h _
  rcases eq_or_ne s 0 with rfl | hs
  · exact (h 0).congr (fun x _ => by simp [scaled])
  exact ((h s).sub (h (q * s))).congr fun x _ => eq_sub_of_add_eq (split hq hs x)

theorem scaled_limit (r) : Tendsto (fun s => scaled 0 s r) (𝓝 0) (𝓝 (starBeta r)) := by
  have h : Continuous fun s => scaled 0 s r := by simp_rw [scaled_zero]; fun_prop
  simpa [scaled] using h.tendsto 0

@[fun_prop] theorem measurable_scaled (q s) : Measurable (scaled q s) := by
  unfold scaled
  split
  · unfold starBeta; fun_prop
  · unfold beta fullBeta; fun_prop

@[fun_prop] theorem measurable_kernel (q s) : Measurable (kernel q s) := by
  unfold kernel; fun_prop

@[fun_prop] theorem measurable_slice (q s τ) : Measurable (slice q s τ) := by
  unfold slice; fun_prop

@[fun_prop] theorem measurable_betaSite (q) : Measurable (betaSite q) := by
  unfold betaSite
  simp_rw [← scaled_unit]
  fun_prop

/-- Region away from the singularity (also for a finite cap, no singularity). -/
def Safe (q : ℕ) (a : ℝ) : Prop := 0 < a ∨ 0 < q ∧ 0 ≤ a

variable {a b : ℝ}

theorem Safe.nonneg (h : Safe q a) : 0 ≤ a := h.elim le_of_lt And.right

theorem Safe.mono (h : Safe q a) (le : a ≤ b) : Safe q b :=
  h.imp (fun ha => ha.trans_le le) (fun ⟨hq, ha⟩ => ⟨hq, ha.trans le⟩)

theorem Safe.mul (h : Safe q a) (hs : 0 < s) : Safe q (s * a) :=
  h.imp (mul_pos hs) (fun ⟨hq, ha⟩ => ⟨hq, mul_nonneg hs.le ha⟩)

theorem Safe.div (h : Safe q a) (hs : 0 < s) : Safe q (a / s) := by
  rw [div_eq_inv_mul]; exact h.mul (by positivity)

theorem star_safe (q s) (ha : 0 < a) (le : a ≤ r) :
    scaled q s r * (1 + r) ^ 4 ≤ (1 + 1 / a) ^ 4 / π := by
  have hr : 0 < r := ha.trans_le le
  calc
    _ ≤ starBeta r * (1 + r) ^ 4 := by gcongr; exact scaled_le_starBeta ..
    _ = (1 + 1 / r) ^ 4 / π := by unfold starBeta; field_simp; ring
    _ ≤ _ := by gcongr

theorem tail_safe (q) (ha : 0 < a) (hs : 0 < s) (le : a ≤ r) :
    s * (scaled q s r * (1 + r) ^ 5) ≤ 16 * (1 + 1 / a) ^ 5 / π := by
  have hr : 0 < r := ha.trans_le le
  rw [← mul_assoc]
  calc
    _ ≤ (16 / (π * r ^ 5)) * (1 + r) ^ 5 := by gcongr; exact scaled_tail _ hs hr
    _ = 16 * (1 + 1 / r) ^ 5 / π := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Fifth-power envelope for fixed positive scale. -/
theorem Safe.tail (h : Safe q a) (hs : 0 < s) :
    ∃ C, 0 < C ∧ ∀ r, a ≤ r → scaled q s r * (1 + r) ^ 5 ≤ C := by
  rcases h with ha | ⟨hq, ha⟩
  · exact ⟨_ / s, by positivity, fun _ hr =>
      (le_div_iff₀' hs).mpr (tail_safe q ha hs hr)⟩
  refine ⟨max ((16 * (1 + 1 / 1) ^ 5 / π) / s) ((q * s) ^ 4 / (64 * π) * (1 + 1) ^ 5),
    by positivity, ?_⟩
  intro r le
  have hr := ha.trans le
  rcases le_total 1 r with h | h
  · exact le_max_of_le_left ((le_div_iff₀' hs).mpr (tail_safe q one_pos hs h))
  apply le_max_of_le_right
  gcongr
  exact scaled_bound hq hs hr

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
