module
public import Mathlib.NumberTheory.PrimeCounting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Real

theorem nth_prime_le (n : ℕ) : Nat.nth Nat.Prime n ≤ (4 * (n+1)) ^ 2 := by
  let x := 4*(n+1)
  have hx : 1 < x := by unfold x; omega
  have hx' : (1:ℝ) < (x:ℝ) := by exact_mod_cast hx
  have h : (n:ℝ) < Nat.primeCounting (x^2) := by
    refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge _)
    push_cast
    rw [lt_div_iff₀ (log_pos (one_lt_pow₀ hx' (by decide : (2:ℕ) ≠ 0)))]
    have a : log ((x:ℝ)^2 + 1) < 2*x := by
      calc
        _ < log ((x+1:ℝ)^2) := log_lt_log (by positivity) (by nlinarith)
        _ ≤ _ := by
          rw [log_pow]; push_cast
          linarith [log_le_sub_one_of_pos (show 0 < (x:ℝ)+1 by positivity)]
    have b :  log ((x:ℝ)^2) ≤ 2*x := by
      rw [log_pow]; push_cast
      linarith [log_le_sub_one_of_pos (show 0 < (x:ℝ) by positivity)]
    calc
      _ ≤ (n:ℝ) * (2*x) := by gcongr
      _ = x^2*(1/2:ℝ) - 2*x := by unfold x; push_cast; ring
      _ ≤ x^2*log (2:ℝ) - 2*x := by
        gcongr; linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
      _ < _ := by gcongr
  by_contra! hn
  apply not_le_of_gt h
  exact_mod_cast (Nat.monotone_primeCounting' hn).trans_eq (Nat.primeCounting'_nth_eq _)

namespace Bound

theorem ExpLin.nth_prime {α : Type*} {u : α → ℝ} {f : α → ℕ}
    (h : ExpLin u (fun i => ↑(f i))) :
    ExpLin u (fun i => ↑(Nat.nth Nat.Prime (f i))) := by
  refine (((ExpLin.const u 4).mul (h.add (ExpLin.const u 1))).pow 2).of_le' (fun i => ?_)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast nth_prime_le (f i)

end Bound
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
