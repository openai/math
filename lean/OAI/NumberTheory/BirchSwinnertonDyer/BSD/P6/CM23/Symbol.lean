module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Audit.Audit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Audit

def k (M : ℚ → ℝ) (t : ℤ) : ℝ :=
  (if t = 0 then 0 else M (1/t)) - M 0

structure Symbol (M : ℚ → ℝ) : Prop where
  even (x) : M (-x) = M x
  int (b : ℤ) : M b = M 0
  shift (x) : M (x+1/2) = -M x
  third : M (1/3) = -M 0
  edge {a b c d t : ℤ} (hc : c ≠ 0) (hd : d ≠ 0) (h : a*d-b*c = 1)
    (e : (c : ZMod 32) = t*d) : M (a/c) - M (b/d) = k M t

namespace Symbol

variable {M : ℚ → ℝ} (hM : Symbol M)
include hM

private lemma neg_k (t : ℤ) : k M (-t) = k M t := by simp [k,hM.even]

private lemma bridge (a b c d t : ℤ) (hc : c ≠ 0 := by decide) (hd : d ≠ 0 := by decide)
    (h : a*d-b*c = 1 ∨ a*d-b*c = -1 := by decide)
    (e : (c : ZMod 32) = t*d ∨ (c : ZMod 32) = (-t)*d := by decide) :
    M (a/c) - M (b/d) = k M t := by
  have p {s : ℤ} (e : (c : ZMod 32) = s*d) : M (a/c) - M (b/d) = k M s := by
    rcases h with h|h
    · exact hM.edge hc hd h e
    simpa [neg_div,hM.even] using hM.edge (a := -a) (b := -b) hc hd (by rw [neg_mul,neg_mul]; omega) e
  rcases e with e|e
  · exact p e
  · exact (p (s := -t) (by rw [Int.cast_neg]; exact e)).trans (hM.neg_k t)

private lemma triangle (c d t : ℤ) (hc : c ≠ 0 := by decide) (hd : d ≠ 0 := by decide)
    (h : d-c = 1 ∨ d-c = -1 := by decide)
    (e : (c : ZMod 32) = t*d ∨ (c : ZMod 32) = (-t)*d := by decide) :
    k M c - k M d = k M t := by
  rw [k,k, _root_.ite_eq_right hc, _root_.ite_eq_right hd, sub_sub_sub_cancel_right]
  simpa only [Int.cast_one] using hM.bridge 1 1 c d t hc hd (by simpa) e

private lemma k1 : k M 1 = 0 := by simpa [k,sub_eq_zero] using hM.int 1
private lemma k2 : k M 2 = -2*M 0 := by
  have : M (1/2) = -M 0 := by simpa using hM.shift 0
  simp only [k,_root_.ite_eq_right (by decide : (2 : ℤ) ≠ 0),Int.cast_ofNat,this]
  linear_combination
private lemma k3 : k M 3 = -2*M 0 := by
  simp only [k,_root_.ite_eq_right (by decide : (3 : ℤ) ≠ 0),Int.cast_ofNat,hM.third]
  linear_combination
private lemma k4 : k M 4 = -M 0 := by
  have u := hM.shift (-(1/4))
  rw [show -(1/4:ℚ)+1/2 = 1/4 by norm_num, hM.even] at u
  simp only [k,_root_.ite_eq_right (by decide : (4 : ℤ) ≠ 0),Int.cast_ofNat]
  linear_combination u/2

private lemma k7 : k M 7 = 0 := sub_eq_self.mp (hM.triangle 8 7 8)
private lemma k9 : k M 9 = 0 := sub_eq_self.mp (hM.triangle 8 9 8)
private lemma k15 : k M 15 = 0 := sub_eq_self.mp (hM.triangle 14 15 14)
private lemma k10 : k M 10 = 0 := by rw [←hM.triangle 2 3 10, hM.k2, hM.k3, sub_self]
private lemma k6 : k M 6 = 0 := by
  have u := hM.triangle 6 7 10
  rwa [hM.k7,hM.k10,sub_zero] at u
private lemma k11 : k M 11 = 2*M 0 := by
  linear_combination - hM.triangle 10 11 2 - hM.k2 + hM.k10
private lemma k12 : k M 12 = M 0 := by
  linear_combination - hM.triangle 4 3 12 + hM.k4 - hM.k3
private lemma k13 : k M 13 = 2*M 0 := by
  linear_combination - hM.triangle 12 13 4 + hM.k12 - hM.k4
private lemma k5 : k M 5 = -2*M 0 := by
  linear_combination - hM.triangle 4 5 12 + hM.k4 - hM.k12
private lemma k14 : k M 14 = 2*M 0 := by
  linear_combination - hM.triangle 6 5 14 + hM.k6 - hM.k5

private lemma k8 : k M 8 = 0 := by
  have g := hM.bridge 3 1 8 3 8
  have u := hM.shift (-(1/8))
  rw [show -(1/8:ℚ)+1/2 = 3/8 by norm_num, hM.even] at u
  simp only [k,_root_.ite_eq_right (by decide : (8 : ℤ) ≠ 0),Int.cast_ofNat,Int.cast_one,u,hM.third] at g ⊢
  linear_combination -g/2

private lemma k16 : k M 16 = M 0 := by
  have g := hM.bridge 7 3 16 7 16
  have v := hM.bridge 1 3 2 7 14
  rw [hM.k14] at v
  have u := hM.shift (-(1/16))
  rw [show -(1/16:ℚ)+1/2 = 7/16 by norm_num, hM.even] at u
  simp only [k,_root_.ite_eq_right (by decide : (16 : ℤ) ≠ 0),Int.cast_ofNat,Int.cast_one,u] at g v ⊢
  have w := hM.shift 0
  rw [zero_add] at w
  linear_combination (-g + v - w) / 2

private lemma table (i : ℕ) (hi : i ≤ 16) :
    k M i = (lookup i - 2 : ℝ) * M 0 := by
  change k M i = ((↑(packed / 8^i % 8) : ℝ) - 2) * M 0
  have k0 : k M 0 = -M 0 := by simp [k]
  interval_cases i <;>
    norm_num [hM.k1, hM.k2, hM.k3, hM.k4, hM.k5, hM.k6, hM.k7, hM.k8,
              hM.k9, hM.k10, hM.k11, hM.k12, hM.k13, hM.k14, hM.k15, hM.k16,
              k0, packed]

omit hM in
private lemma index_data (c d : ℕ) (hd : d % 2 = 1) :
    ∃ t : ℕ, t ≤ 16 ∧ lookup (index c d) = lookup t ∧
      ((c : ZMod 32) = t * d ∨ (c : ZMod 32) = (-t) * d) := by
  let j := index c d
  have hj : j < 32 := Nat.mod_lt _ (by decide)
  have e : (j : ZMod 32) * d = c := by
    have d8 : (d : ZMod 32)^8 = 1 := by
      have f : ∀ x : ZMod 32, x.val % 2 = 1 → x^8 = 1 := by decide
      exact f _ (by rw [ZMod.val_natCast]; omega)
    change (↑(c*d^7%32:ℕ) : ZMod 32) * d = _
    rw [ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow,mul_assoc,←pow_succ,d8,mul_one]
  by_cases h : j ≤ 16
  · exact ⟨j, h, rfl, .inl e.symm⟩
  · refine ⟨32-j, by omega, ?_, .inr ?_⟩
    · change lookup j = _
      have : 17 ≤ j := by omega
      interval_cases j <;> decide
    · rw [Nat.cast_sub hj.le, show ((32:ℕ) : ZMod 32) = 0 by decide,zero_sub,neg_neg,e]

omit hM in
private lemma lookup_bound (c d : ℕ) : lookup (index c d) ≤ 4 := by
  have : index c d < 32 := Nat.mod_lt _ (by decide)
  interval_cases index c d <;> decide

private lemma step {a b : ℤ} {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (h : a*d-b*c = 1) :
    M (a/c) - M (b/d) = (Audit.edge c d - 2 : ℝ) * M 0 := by
  change _ = ((↑(if d % 2 = 1 then lookup (index c d) else 4 - lookup (index d c)) : ℝ) - 2) * M 0
  split
  next g =>
    obtain ⟨t,ht,f,e⟩ := index_data c d g
    rw [f, ← hM.table t ht]
    simpa using hM.bridge a b c d t (by simp [hc]) (by simp [hd]) (.inl h) (by simpa using e)
  next g =>
    have dd : (d : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
    have cc : (c : ZMod 2) ≠ 0 := by
      intro u
      apply_fun (fun v : ℤ => (v : ZMod 2)) at h
      simp [dd,u] at h
    have : c % 2 = 1 := by rw [Ne, ZMod.natCast_eq_zero_iff] at cc; omega
    obtain ⟨t,ht,f,e⟩ := index_data d c this
    rw [Nat.cast_sub (lookup_bound ..), Nat.cast_ofNat, f]
    have u : M (b/d) - M (a/c) = (lookup t - 2 : ℝ) * M 0 := by
      rw [← hM.table t ht]
      simpa using hM.bridge b a d c t (by simp [hd]) (by simp [hc]) (.inr (by omega)) (by simpa using e)
    linear_combination -u

omit hM in
private lemma edge_le (c d : ℕ) : Audit.edge c d ≤ 4 := by
  unfold Audit.edge
  split
  · exact lookup_bound ..
  · exact Nat.sub_le ..

omit hM in
lemma route_le (n c d : ℕ) : route n c d ≤ 4*n+1 := by
  induction n generalizing c d with
  | zero => exact le_rfl
  | succ n ih =>
    cases d with
    | zero => change 2*(n+1)+1 ≤ _; omega
    | succ d =>
      change Audit.edge c _ + route n _ (c % (d+1)) ≤ _
      exact (Nat.add_le_add (edge_le ..) (ih ..)).trans (by omega)

omit hM in
private lemma budget {n c d : ℕ} (pos : 0 < d) (lt : d < c) (time : c*(c+d) ≤ 2^n) :
    0 < n ∧ d*(d+c%d) ≤ 2^(n-1) := by
  have cd : d + c%d ≤ c := by
    have f : 1 ≤ c/d := (Nat.le_div_iff_mul_le pos).mpr (by simpa using lt.le)
    have := Nat.mul_le_mul_left d f
    have := Nat.mod_add_div c d
    omega
  cases n with
  | zero =>
    exact (show False from (by decide : ¬ 4 ≤ 2^0)
      ((Nat.mul_le_mul (by omega : 2 ≤ c) (by omega : 2 ≤ c+d)).trans time)).elim
  | succ n =>
    rw [pow_succ] at time
    have : 2 * d*(d+c%d) ≤ (c+d)*c := Nat.mul_le_mul (by omega) cd
    rw [Nat.mul_comm (c+d),Nat.mul_assoc] at this
    exact ⟨by omega,by rw [Nat.add_sub_cancel]; omega⟩

omit hM in
private lemma route_succ (n c d : ℕ) (p : 0 < d) :
    route (n+1) c d = Audit.edge c d + route n d (c%d) := by
  cases d
  · omega
  · rfl

lemma route_formula {n c d : ℕ} {a b : ℤ} (lt : d < c) (time : c*(c+d) ≤ 2^n)
    (eq : a*d-b*c = 1) :
    M (a/c) = (route n c d - 2*(n:ℝ)) * M 0 := by
  induction n using Nat.strong_induction_on generalizing c d a b with
  | h n ih =>
    obtain hd | hd := Nat.eq_zero_or_pos d
    · subst d
      have ce : (c:ℤ) ∣ 1 := ⟨-b, by simpa [mul_comm] using eq.symm⟩
      have : c = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast ce)
      subst c
      have : route n 1 0 = 2*n+1 := by cases n <;> rfl
      simp [this,hM.int]
    obtain ⟨pos, time'⟩ := budget hd lt time
    cases n with
    | zero => omega
    | succ n =>
      have step := hM.step (by omega) (by omega) eq
      have tail : M (b/d) = (route n d (c%d) - 2*(n:ℝ)) * M 0 := by
        rw [← hM.even, ← neg_div, ← Int.cast_neg]
        apply ih n (by omega) (Nat.mod_lt _ hd) time' (b := -(a - b * (c/d:ℕ)))
        have md : ((c%d:ℕ):ℤ) + (d:ℤ)*((c/d:ℕ):ℤ) = c := by exact_mod_cast Nat.mod_add_div c d
        linear_combination eq - b*md
      rw [route_succ _ _ _ hd]
      push_cast
      linear_combination step + tail

end Symbol

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
