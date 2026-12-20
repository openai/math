module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.ChargeMoment
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackWidth

/-!
# Mean width bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness


open Sheet PermCharge
open scoped BigOperators

variable {C : Sheet} [C.Length] [C.Complete]
variable {ι I : Type*} [Finite ι] [Fintype I]

namespace Sheet.Stack

variable (s : C.Stack ι) {J : Type*} [Fintype J]

/-- A second moment bound by sector yields a bound on expected squared
size of the charge. -/
theorem expect_size_chargeFlag_sq_le (a : J → ι → ℝ) {B : ℝ}
    (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, size (s.chargeFlag (a j)) ^ 2 ≤ s.total.rk * B := by
  let := Fintype.ofFinite ι
  simp_rw [size_chargeFlag_sq, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [rk_total, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (s.part i).rk_nonneg

theorem expect_size_chargeFlag_le [Nonempty J] (a : J → ι → ℝ) {B : ℝ}
    (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, size (s.chargeFlag (a j)) ≤ Real.sqrt s.total.rk * Real.sqrt B := by
  rw [← Real.sqrt_mul s.total.rk_nonneg]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (s.expect_size_chargeFlag_sq_le a h)
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => size (s.chargeFlag (a j))) (fun _ => 1)

theorem expect_width_le [Nonempty J] {x : s.total.Flag} {L : ℝ}
    (hx : InCap (-L) L x) (a : J → ι → ℝ) {B : ℝ}
    (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, s.width x (a j) ≤ 2 * L * Real.sqrt B * s.total.rk := by
  have hsize := hx.size_le_sqrt
  rw [Ob.rate_flag] at hsize
  calc
    _ ≤ 𝔼 j, 2 * size x * size (s.chargeFlag (a j)) :=
      Finset.expect_le_expect fun j _ => s.width_le ..
    _ ≤ 2 * (L * Real.sqrt s.total.rk) * (Real.sqrt s.total.rk * Real.sqrt B) := by
      rw [← Finset.mul_expect]
      have h2 := s.expect_size_chargeFlag_le a h
      exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left hsize (by norm_num)) h2
        (mul_nonneg (by norm_num) (size_nonneg _)) (by positivity)
    _ = _ := by
      linear_combination 2 * L * Real.sqrt B * Real.sq_sqrt s.total.rk_nonneg

end Sheet.Stack

namespace PermObj

variable [DecidableEq I] (P : PermObj C ι I)

theorem pooledWidth_nonneg (n : ℕ) : 0 ≤ P.pooledWidth n :=
  Finset.expect_nonneg fun _ _ => P.X.width_nonneg ..

theorem pooledWidth_le {L : ℝ} (h : InCap (-L) L P.F) (n : ℕ) :
    P.pooledWidth n ≤ 2 * L * Real.sqrt n * P.X.total.rk :=
  P.X.expect_width_le h _ (fun i => expect_pooled_sq_le (P.π i))

end PermObj

end OAI.NumberTheory.BSD.RADCOM
