module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.ArchCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Clear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal



namespace Ops

variable {p : Nat.Primes} {O : Ops p} [Laws O]

section finite
variable {a b : Type} [Finite a] [Finite b]

theorem len_at_zero {X : Matrix a b O.F} (h : O.FI X) :
    O.len X 0 = 0 := by
  simpa only [pow_zero, one_smul] using Laws.len_pow h 0

theorem rank_bound {X : Matrix a b O.A} (h : O.AI X) (k : ℕ) (t : ℝ)
    (ht : (Real.exp 1 + 1) * Real.exp t < (p.val : ℝ)^k) :
    O.rank (O.Rm X) ≤ O.len (O.Fm X) k + O.cost (O.Rm X) t := by
  simpa only [ENNReal.ofReal_one, mul_one] using Laws.rank_round h k 1 t ht

theorem rank_small {X : Matrix a b O.A} (h : O.AI X) :
    O.rank (O.Rm X) ≤ O.cost (O.Rm X) (-2) := by
  have hlt : (Real.exp 1 + 1) * Real.exp (-2) < (p.val : ℝ)^0 := by
    rw [pow_zero, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.add_one_le_exp 1]
  simpa only [len_at_zero h.finite, zero_add] using rank_bound h 0 (-2) hlt

end finite

variable {I : Type*} {n : I → ℕ} {a b : I → Type}
variable [∀ i, Finite (a i)] [∀ i, Finite (b i)]
variable {X : ∀ i, Matrix (a i) (b i) O.A}

/-- Upgrade using negligible rank. -/
theorem ultra_of_rank {Y : ∀ i, Matrix (a i) (b i) O.R}
    (hb : O.Heavy n Y)
    (hr : Negligible n (fun i ↦ O.rank (Y i))) : O.Ultra n Y := by
  obtain ⟨d,hb⟩ := hb
  intro k
  refine (hb.add (hr.add ((hr.pow_mul d).add (hr.pow_mul k)))).of_le ?_
  intro i
  have h := Laws.cost_shrink (Y i) ((n i:ℝ)^d) ((n i:ℝ)^d + (n i:ℝ)^k)
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, mul_comm (O.rank _),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, add_mul,
    add_mul, one_mul] at h
  exact h

private theorem reserve (p : Nat.Primes) (n : I → ℕ) (c : ℕ) :
    ∀ᶠ i in comap n atTop,
      (Real.exp 1 + 1) * Real.exp (polylog c (n i)) < (p.val : ℝ)^(n i ^ 2) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  filter_upwards [event_nat n 2, event_polylog_linear n c one_pos,
    event_linear_sq n 3 (Real.log_pos hp)] with i hn h h'
  have h2 : Real.exp 1 + 1 ≤ Real.exp (1+1) := by
    rw [Real.exp_add]
    nlinarith only [Real.add_one_le_exp 1]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  calc
    _ < Real.exp (((n i:ℝ)^2) * Real.log (p.val)) :=
      Real.exp_lt_exp.mpr (by linarith only [hn,h,h'])
    _ = _ := by
      rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (by linarith only [hp])]

theorem rank_of_len
    (hint : ∀ i, O.AI (X i))
    (hcheap : O.Cheap n (fun i ↦ O.Rm (X i)))
    (hlen : Negligible n (fun i ↦ O.len (O.Fm (X i)) (n i ^ 2))) :
    Negligible n (fun i ↦ O.rank (O.Rm (X i))) := by
  obtain ⟨c, h⟩ := hcheap
  apply (hlen.add h).mono
  filter_upwards [reserve p n c] with i hp using rank_bound (hint i) _ _ hp

theorem rank_of_tiny
    (hint : O.AClear X)
    (htiny : O.Tiny n (fun i ↦ O.Rm (X i))) :
    Negligible n (fun i ↦ O.rank (O.Rm (X i))) := by
  obtain ⟨d,hd,h⟩ := hint
  obtain ⟨c,hc,hc'⟩ := htiny.nsmul d
  apply hc'.mono
  filter_upwards [event_nat n 2,event_linear_sq n 1 hc] with i hi h'
  rw [← Laws.rank_nsmul _ hd, ← map_nsmul]
  exact (rank_small (h i)).trans (Laws.cost_mono _ (by linarith only [hi,h']))

theorem ultra_of_tiny
    (hint : O.AClear X)
    (htiny : O.Tiny n (fun i ↦ O.Rm (X i))) :
    O.Ultra n (fun i ↦ O.Rm (X i)) :=
  ultra_of_rank htiny.cheap.heavy (rank_of_tiny hint htiny)

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
