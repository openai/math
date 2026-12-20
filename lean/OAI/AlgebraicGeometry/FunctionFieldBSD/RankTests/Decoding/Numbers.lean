module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Rectangles.Strip

/-!
# Rates for choosing scales
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Decode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open Rectangle
open scoped Kronecker

open Filter Topology

def cap (D K r n : ℕ) := (n ^ D) ^ (n ^ 2) * (n ^ K) ^ (3*r*n^4)

structure Large (α : ℝ) (D K r n : ℕ) : Prop where
  lower : 1 < n
  big : (1000 : ℝ) ≤ (n:ℝ)^5
  errTest : (n:ℝ)^4 * ((n:ℝ)^2 * (1 / (n:ℝ)^10) + 2^n * α^(n^2)) ≤ toll
  small : 3 * (cap D K r n : ℝ) ≤ 2 ^ ((n:ℝ)^5/1000)
  errApp : (n:ℝ)^4 * ((3*r*(n:ℝ)^4) * (1 / (n:ℝ)^30)) ≤ toll


lemma often_large {α : ℝ} (ha : 0 ≤ α) (ha' : α < 1) (D K r : ℕ) :
    ∀ᶠ n in atTop, Large α D K r n := by
  have pow (j : ℕ) (hj : j ≠ 0) : Tendsto (fun n : ℕ => (n:ℝ)^j) atTop atTop :=
    (tendsto_pow_atTop hj).comp tendsto_natCast_atTop_atTop
  have lim := ((pow 4 (by decide)).const_div_atTop 1).add
    (tendsto_pow_const_mul_const_pow_of_lt_one 4
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  rw [add_zero] at lim
  filter_upwards [
    eventually_ge_atTop 3,
    (pow 5 (by decide)).eventually (eventually_ge_atTop 1000),
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').eventually
      (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    lim.eventually (ge_mem_nhds toll_pos),
    eventually_poly_le (1 + D + K * (3*r)) (show (0:ℝ) < 1/1000 by norm_num),
    ((pow 22 (by decide)).const_div_atTop (3*r)).eventually (ge_mem_nhds toll_pos)]
    with n hn big geo trade exp app
  have one : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have pos : 0 < (n:ℝ) := by linarith
  refine ⟨by omega, big, ?_, ?_, ?_⟩
  · apply le_trans _ trade
    rw [mul_add,pow_two n,pow_mul,← mul_pow]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    gcongr
    change α^n ≤ 1/4 at geo
    linarith
  · unfold cap
    push_cast
    rw [show (n:ℝ)^5/1000 = 1/1000 * n * ((n^4:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast (by norm_num)]
    calc
      _ ≤ (n:ℝ)^(n^4) * (((n:ℝ)^D)^(n^4) * ((n:ℝ)^K)^(3*r*n^4)) := by
        have base : (1:ℝ) ≤ (n:ℝ)^D := one_le_pow₀ one
        gcongr
        · exact (show (3:ℝ) ≤ (n:ℝ) by exact_mod_cast hn).trans
            (le_self_pow₀ one (by positivity))
        · omega
      _ = ((n:ℝ)^(1+D+K*(3*r)))^(n^4) := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_trans (by gcongr;omega) exp) _
  · exact le_trans (le_of_eq (by field_simp)) app

end Decode
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
