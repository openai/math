module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Bound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Clip

/-!
# Basic costs for fiber truncation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

open Real
open Pole (H H_nonneg)

/-- A logarithmic bound on a section at all places. -/
def Tight (P : Pencil) (s : P.USec) (p : Pole) : Prop :=
  ∀ v : AbsPlace, s.l1 v ≤ exp (p (.inl v))

namespace Tight

variable {s t : P.USec} {p q : Pole}

lemma mono (hs : P.Tight s p) (h : p ≤ q) : P.Tight s q :=
  fun v ↦ (hs v).trans (exp_le_exp.mpr (h _))

lemma zero : P.Tight 0 p := by intro; simp [exp_nonneg]
lemma mon {m : P.Mon} : P.Tight (P.uMon m) 0 := by intro; simp
lemma one : P.Tight 1 0 := mon

lemma sub (hs : P.Tight s p) (ht : P.Tight t p) : P.Tight (s-t) (p + H) := by
  intro v
  rw [sub_eq_add_neg,Pole.add_apply,Pole.H_inl]
  split
  · rw [exp_add]
    refine (s.l1_add_le ..).trans ?_
    rw [Sec.l1_neg]
    refine (add_le_add (hs v) (ht v)).trans ?_
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_nonneg _)
  · rename_i h
    rw [add_zero]
    refine (Sec.l1_nonarch v (AbsPlace.nonarch h) ..).trans ?_
    rw [Sec.l1_neg]
    exact max_le (hs v) (ht v)


lemma sum {I : Type*} {z : Finset I} {f : I → P.USec}
    (h : ∀ i ∈ z, P.Tight (f i) p) {r : ℝ} (hr : z.card ≤ r+1) :
    P.Tight (∑ i ∈ z, f i) (p + r • H) := by
  intro v
  rw [Pole.add_apply,Pole.smul_apply,Pole.H_inl]
  split
  · rw [mul_one,exp_add]
    refine (Sec.l1_sum_le ..).trans ((Finset.sum_le_sum (fun i hi ↦ h i hi v)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hr.trans (add_one_le_exp r)) (exp_nonneg _)
  · rename_i hv
    rw [mul_zero,add_zero]
    exact Sec.l1_sum_le_of_nonarch v (AbsPlace.nonarch hv) (exp_nonneg _) fun i hi ↦ h i hi v

lemma smul (hs : P.Tight s p) {a : Qbar} (ha : q.Fits a) : P.Tight (a • s) (q+p) := by
  intro v
  rw [Sec.l1_smul,Pole.add_apply,exp_add]
  exact mul_le_mul (ha v) (hs v) (s.l1_nonneg v) (exp_nonneg _)

lemma mul (hs : P.Tight s p) (ht : P.Tight t q) : P.Tight (s*t) (P.lFee+p+q) := by
  intro v
  rw [Pole.add_apply,Pole.add_apply,exp_add,exp_add]
  exact (P.l1_mul ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hs v) (exp_nonneg _))
    (ht v) (t.l1_nonneg v) (by positivity))


lemma mul_pow (hs : P.Tight s p) (ht : P.Tight t q) (n : ℕ) :
    P.Tight (s*t^n) (p + (n : ℝ) • (q + P.lFee)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, ← mul_assoc,Nat.cast_succ,add_smul,one_smul]
    exact (ih.mul ht).mono (le_of_eq (by abel))

lemma pow (hs : P.Tight s p) (n : ℕ) : P.Tight (s^n) ((n : ℝ) • (p + P.lFee)) := by
  simpa using one.mul_pow hs n

end Tight


def bernFee (P : Pencil) (p : Pole) : Pole :=
  (2 : ℝ) • (p + H + P.lFee) + (5 : ℝ) • H

lemma bern_tight {s t : P.USec} {p : Pole} (hs : P.Tight s p) (ht : P.Tight t p) (r : ℕ) :
    P.Tight (P.bern r s t) ((r : ℝ) • P.bernFee p) := by
  have eq : (r : ℝ) • P.bernFee p =
    ((4*r : ℝ) • H + (2*r : ℝ) • (p + H + P.lFee)) + (r : ℝ) • H := by
    unfold bernFee
    module
  rw [eq]
  refine Tight.sum (fun j hj ↦ ?_) ?_
  · have le := (Finset.mem_Icc.mp hj).2
    refine (((hs.mono (le_add_of_nonneg_right H_nonneg)).pow j).mul_pow (ht.sub hs) _).smul (q := (4*r : ℝ) • H) ?_
      |>.mono (le_of_eq ?_)
    · refine (Pole.fits_natCast _).mono (smul_le_smul_of_nonneg_right ?_ H_nonneg)
      rw [log_le_iff_le_exp (by exact_mod_cast Nat.choose_pos le)]
      calc
        _ ≤ (2:ℝ)^(2*r) := by exact_mod_cast Nat.choose_le_two_pow ..
        _ ≤ exp 2 ^ (2*r) := pow_le_pow_left₀ (by norm_num)
          (by linarith [add_one_le_exp 2]) _
        _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
    · rw [← add_smul, ← Nat.cast_add, Nat.add_sub_of_le le]
      push_cast
      rfl
  · rw [Nat.card_Icc]
    exact_mod_cast (show _ ≤ r + 1 by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
