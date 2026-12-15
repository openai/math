module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

import OAI.NumberTheory.Beal.Cone.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Real
open scoped BigOperators

open Equiv

private theorem zig_bound (n : ℤ) : (intEquivNat n : ℝ) ≤ 2 * |(n : ℝ)| := by
  have h : (intEquivNat n : ℤ) ≤ 2 * |n| := by
    cases n with
    | ofNat k =>
      change ((2 * k : ℕ) : ℤ) ≤ _
      simp
    | negSucc k =>
      change ((2 * k + 1 : ℕ) : ℤ) ≤ _
      rw [abs_of_neg (Int.negSucc_lt_zero k)]
      omega
  exact_mod_cast h

private def charge (s : ℝ) (n : ℤ) : ℝ :=
  s + (intEquivNat n + 1) * exp (-s)

-- We compare to the probability (1-q) q^k for k the zigzag encoding.
private theorem charge_kraft (s : ℝ) (t : Finset ℤ) :
    ∑ n ∈ t, exp (-charge s n) ≤ 1 := by
  let E := exp (-s)
  let q := exp (-E)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _))
  have h1q := sub_pos.mpr hq'
  have hs := intEquivNat.hasSum_iff.mpr
    ((hasSum_geometric_of_lt_one hq hq').mul_right (1-q))
  rw [inv_mul_cancel₀ h1q.ne'] at hs
  simp only [Function.comp_def] at hs
  refine le_trans ?_ (sum_le_hasSum t (by intros; positivity) hs)
  have h : q * E ≤ 1-q := by
    rw [le_sub_iff_add_le, ← mul_add_one]
    exact (mul_le_mul_of_nonneg_left (add_one_le_exp E) hq).trans
      (le_of_eq (by simp [q, ← exp_add]))
  refine Finset.sum_le_sum fun n _ => le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hq _))
  unfold q
  rw [show -charge s n = intEquivNat n * -E + (-E + -s) by unfold charge E; ring,
    exp_add, exp_nat_mul, exp_add]

private theorem charge_le {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    charge s ⌊z.re + z.im⌋ ≤ (s + 5) + ‖z‖^2 * (2 * exp (-s)^2) := by
  have hf : |(⌊z.re + z.im⌋ : ℝ)| ≤ 2 * ‖z‖ + 1 := by
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    have hi := abs_le.mp (Complex.abs_im_le_norm z)
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (z.re + z.im)]
    · linarith [Int.floor_le (z.re + z.im)]
  unfold charge
  calc
    _ ≤ s + (2 * (2 * ‖z‖ + 1) + 1) * exp (-s) := by
      grw [zig_bound, hf]
    _ ≤ _ := by
      have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      linear_combination 3 * he + 2 * (sq_nonneg (‖z‖ * exp (-s) - 1))

theorem tap_floor_bound {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X : Type} [Fintype X] [Nonempty X] {E : Env X} {J : Sector}
    {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (z : X → ℂ)
    (ht : E.Typed J z) (hm : (𝔼 x, ‖z x‖^2) ≤ exp s ^ 2) :
    let f : ι → X → ℤ := fun _ x => ⌊(z x).re + (z x).im⌋
    (Read.tap (up b) f : Read L (fun _ => E)).Bound (Read.tap (up a) f)
      (Asymptotic.const u (J.mass * (b - a) * (s + 7))) := by
  refine (Read.tap_bound _ _ (.of_forall fun _ => ht.post (fun v => ⌊v.re + v.im⌋))
    (fun _ => charge s) (.of_forall fun _ t _ => charge_kraft s t)).weaken ?_
  simp only [temp_up, max_eq_left (sub_nonneg.mpr hab), Sector.width_const, tsum_fintype,
    Nat.card_eq_fintype_card, Asymptotic.mk_const, Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg J.mass_pos.le (sub_nonneg.mpr hab))
  rw [← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  refine (Finset.expect_le_expect fun x _ => charge_le hs (z x)).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul]
  grw [hm]
  rw [mul_left_comm, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero]
  linarith

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
