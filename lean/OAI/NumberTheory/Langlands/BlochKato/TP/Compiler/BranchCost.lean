module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Branch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Vat

/-!
# Size estimates in the binomial recursion

Two charges. A tight charge that composes exactly, and a cruder local
bound that is small on narrow branches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
open MPoly Binomial

def arch (x : ℝ) : Label := (x,0)

lemma arch_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ arch x := ⟨h,le_rfl⟩
lemma arch_add (x y : ℝ) : arch (x+y) = arch x + arch y :=
  Prod.ext rfl (add_zero (0 : ℕ → ℝ)).symm
lemma arch_mul (x y : ℝ) : arch (x*y) = x • arch y :=
  Prod.ext rfl (smul_zero x).symm

lemma raw_nonneg (f : Film) : 0 ≤ rawCost f :=
  ⟨h_nonneg f,width_nonneg f⟩

lemma raw_mul (f g : Film) :
    rawCost (f*g) ≤ rawCost f + rawCost g :=
  ⟨h_mul_le f g,width_mul_le f g⟩

lemma raw_one : rawCost 1 = 0 := Prod.ext h_one width_one

lemma raw_pow (f : Film) (n : ℕ) :
    rawCost (f^n) ≤ (n:ℝ) • rawCost f := by
  induction n with
  | zero => rw [pow_zero,raw_one,Nat.cast_zero,zero_smul]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact (raw_mul ..).trans (add_le_add ih le_rfl)

lemma raw_nat (n : ℕ) :
    rawCost n = arch (Real.log n) :=
  Prod.ext (h_natCast n) (width_natCast n)

namespace Stock.Branch
open Finset

variable {n : ℕ} (b : Branch n) {x y : Film} {p : Label}

lemma two_exp (n : ℕ) : ((2^n:ℕ):ℝ) ≤ Real.exp n := by
  rw [Nat.cast_pow, ← mul_one (n:ℝ), Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have := Real.add_one_le_exp (1:ℝ)
  norm_num at *
  exact this

lemma log_d_le : Real.log b.d ≤ n := by
  rw [← Real.exp_le_exp, Real.exp_log (Nat.cast_pos.mpr b.d_pos)]
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr b.d_le)
  exact two_exp n

lemma log_ratio_le (h : b.s ≠ 0) (r : Bool) :
    Real.log (b.ratio h r) ≤ b.m * Real.log n := by
  rw [← Real.log_pow]
  apply Real.log_le_log (Nat.cast_pos.mpr (b.ratio_pos h r))
  exact_mod_cast b.ratio_le h r

/-- Tight arch/marker label charge from operand bound. -/
def tight (p : Label) : Label :=
  (b.m:ℝ) • p + arch (n - Real.log b.d)

lemma tight_nonneg (hp : 0 ≤ p) : 0 ≤ b.tight p :=
  add_nonneg (smul_nonneg (Nat.cast_nonneg _) hp)
    (arch_nonneg (sub_nonneg.mpr b.log_d_le))

lemma tight_root (s) (h : n + 1 = 2 ^ s) (p : Label) :
    (root s h).tight p = (n:ℝ) • (p + arch 1) := by
  rw [tight, d_root, Nat.cast_one, Real.log_one, sub_zero, smul_add, ← arch_mul, mul_one]
  rfl

lemma tight_kid (h : b.s ≠ 0) (r : Bool) (p : Label) :
    (b.kid h r).tight p + (b.half:ℝ) • p + rawCost (b.ratio h r) =
      b.tight p := by
  unfold tight
  rw [raw_nat, add_right_comm ((_:ℝ) • p) (arch _) (_ • p), ← add_smul,
    ← Nat.cast_add, b.kid_m, add_assoc, ← arch_add, ← b.d_ratio h r, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr b.d_pos.ne')
      (Nat.cast_ne_zero.mpr (b.ratio_pos h r).ne')]
  rw [← sub_sub, sub_add_cancel]

/-- Crude charge small on narrow branches. -/
def quick (p : Label) : Label :=
  (b.m:ℝ) • (p + arch (Real.log n + 1))

lemma integral_subsum (hx : Integral x) (hy : Integral y) (s : Finset ℕ) :
    Integral (∑ i ∈ s, b.term x y i) :=
  integral_sum _ _ (fun _ _ => ((hx.pow _).mul (hy.pow _)).mul (integral_natCast _))

lemma integral_poly (hx : Integral x) (hy : Integral y) :
    Integral (b.poly x y) :=
  b.integral_subsum hx hy _

lemma integral_piece (hx : Integral x) (hy : Integral y) (h : b.s ≠ 0) (r : Bool) :
    Integral (b.piece x y h r) := by
  rw [piece_eq]; exact b.integral_subsum hx hy _

variable (hx : rawCost x ≤ p) (hy : rawCost y ≤ p)

include hx hy

lemma raw_term {i} (hi : i ∈ b.band) :
    rawCost (b.term x y i) ≤ (b.m:ℝ) • p + arch (Real.log (b.c i)) := by
  rw [term, ← raw_nat]
  apply (raw_mul ..).trans (add_le_add _ le_rfl)
  have he : (i - b.lo) + (b.hi - i) = b.m := by
    have := b.span; obtain ⟨_,_⟩ := mem_Icc.mp hi; omega
  apply (raw_mul ..).trans
  rw [← he,Nat.cast_add,add_smul]
  exact add_le_add
    ((raw_pow ..).trans (smul_le_smul_of_nonneg_left hx (Nat.cast_nonneg _)))
    ((raw_pow ..).trans (smul_le_smul_of_nonneg_left hy (Nat.cast_nonneg _)))

lemma raw_subsum {s : Finset ℕ} (hs : s ⊆ b.band) {z : ℝ}
    (hz : 0 ≤ z) (he : ((∑ i ∈ b.band, b.c i : ℕ) : ℝ) ≤ Real.exp z) :
    rawCost (∑ i ∈ s, b.term x y i) ≤ (b.m:ℝ) • p + arch z := by
  let q := (b.m:ℝ) • p
  have hq : 0 ≤ q := smul_nonneg (Nat.cast_nonneg _) ((raw_nonneg x).trans hx)
  constructor
  · change h _ ≤ q.1 + z
    rw [← Real.exp_le_exp, exp_h]
    apply maxMass_le (Real.one_le_exp_iff.mpr (add_nonneg hq.1 hz))
    intro σ
    apply (mass_sum_le ..).trans
    rw [Real.exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [Nat.cast_sum,mul_sum]
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mass_nonneg ..))
    apply sum_le_sum
    intro i hi
    have hle : h (b.term x y i) ≤ q.1 + Real.log (b.c i) :=
      (b.raw_term hx hy hi).1
    rw [← Real.exp_le_exp,exp_h,Real.exp_add,
      Real.exp_log (Nat.cast_pos.mpr (b.c_pos hi))] at hle
    exact (mass_le ..).trans hle
  · change width _ ≤ q.2 + 0
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,width_zero,add_zero]
      exact hq.2
    | insert i s hi ih =>
      rw [sum_insert hi]
      exact (width_add_le _ _).trans (sup_le
        (b.raw_term hx hy (hs (mem_insert_self ..))).2
        (ih ((subset_insert ..).trans hs)))

lemma raw_poly :
    rawCost (b.poly x y) ≤ b.tight p := by
  refine b.raw_subsum hx hy (Subset.refl _)
    (sub_nonneg.mpr b.log_d_le) ?_
  have hd : 0 < (b.d:ℝ) := Nat.cast_pos.mpr b.d_pos
  rw [Real.exp_sub, Real.exp_log hd, le_div_iff₀ hd, mul_comm, ← Nat.cast_mul]
  apply le_trans _ (two_exp n)
  apply Nat.cast_le.mpr
  rw [← Nat.sum_range_choose, mul_sum, sum_congr rfl (fun i hi => b.d_mul hi)]
  exact sum_le_sum_of_subset
    (fun i hi => mem_range.mpr (Nat.lt_succ_iff.mpr (b.le_of_mem hi)))

lemma raw_piece (hn : 0 < n) (h : b.s ≠ 0) (r : Bool) :
    rawCost (b.piece x y h r) ≤ b.quick p := by
  rw [piece_eq,quick,smul_add, ← arch_mul]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine b.raw_subsum hx hy (b.kid_subset h r)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.log_nonneg hn') zero_le_one)) ?_
  have sum : ∑ i ∈ b.band, b.c i ≤ n ^ b.m * (b.m + 1) := by
    apply (sum_le_sum (fun _ hi => b.c_le hi)).trans
    have hcard : #b.band = b.m + 1 := by
      have := b.span
      rw [band,Nat.card_Icc]; omega
    rw [sum_const, hcard, smul_eq_mul, mul_comm]
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr sum)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,Nat.cast_one,
    mul_add (b.m:ℝ) (Real.log n),
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hn'),mul_one]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

end Stock.Branch
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
