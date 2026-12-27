module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Nat.Choose.Bounds


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Polynomial Real

namespace BSD.P2.Collision

structure Gauge (K : Type*) [Field K] where
  av : AbsoluteValue K ℝ
  H : ℝ
  cases : H = 0 ∨ H = 1
  ultra : H = 0 → IsNonarchimedean av

namespace Gauge

variable {K : Type*} [Field K] (v : Gauge K)

structure Fits (p : K[X]) (r : ℝ) : Prop where
  coeff (i) : v.av (p.coeff i) ≤ exp r
  total : v.H = 1 → ∀ s : Finset ℕ, ∑ i ∈ s, v.av (p.coeff i) ≤ exp r

lemma H_nn : 0 ≤ v.H := by rcases v.cases with h|h <;> simp [h]

variable {ι : Type*} {r s : ℝ} {p q : K[X]} {a : K} {d : ℕ}

lemma two_exp : (2:ℝ) ≤ exp 1 := (add_one_le_exp 1).trans' (by norm_num)

lemma of_modes
    (h0 : v.H = 0 → ∀ i, v.av (p.coeff i) ≤ exp r)
    (h1 : v.H = 1 → ∀ s : Finset ℕ, ∑ i ∈ s, v.av (p.coeff i) ≤ exp r) :
    v.Fits p r := by
  refine ⟨fun i => ?_, h1⟩
  rcases v.cases with h|h
  · exact h0 h i
  · simpa using h1 h {i}

lemma of_ultra (h0 : v.H = 0) (h : ∀ i, v.av (p.coeff i) ≤ exp r) : v.Fits p r :=
  ⟨h, fun h1 => (zero_ne_one (h0.symm.trans h1)).elim⟩

lemma monomial_fit (i) (h : v.av a ≤ exp r) : v.Fits (monomial i a) r := by
  apply v.of_modes
  · intro _ j
    rw [coeff_monomial]; split
    · exact h
    · rw [map_zero]; exact (exp_pos _).le
  · intro _ s
    simp only [coeff_monomial, apply_ite v.av, map_zero, sum_ite_eq]
    split
    · exact h
    · exact (exp_pos r).le

lemma C_fit (h : v.av a ≤ exp r) : v.Fits (C a) r := v.monomial_fit 0 h

lemma zero_fit (r : ℝ) : v.Fits 0 r := by
  rw [← C_0]
  apply v.C_fit
  rw [map_zero]
  exact (exp_pos _).le

lemma one_fit : v.Fits 1 0 := v.C_fit (a := 1) (by simp)

lemma X_fit : v.Fits X 0 := v.monomial_fit 1 (a := 1) (by simp)

lemma sum_ultra (h0 : v.H = 0) {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, v.av (f i) ≤ exp r) :
    v.av (∑ i ∈ s, f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,map_zero]; exact (exp_pos _).le
  · exact ((v.ultra h0).apply_sum_le_sup hne).trans (sup'_le _ _ h)

lemma av_nat (n : ℕ) : v.av n ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (v.av.add_le _ _).trans (add_le_add h (map_one _).le)

lemma av_choose (n k : ℕ) : v.av (n.choose k) ≤ exp (n * v.H) := by
  rcases v.cases with h|h
  · rw [h,mul_zero,exp_zero]
    exact (v.ultra h).apply_natCast_le_one (map_zero_le v.av 1) (map_one v.av)
  · rw [h, exp_nat_mul]
    apply (v.av_nat _).trans
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) two_exp n)
    exact_mod_cast Nat.choose_le_two_pow n k

lemma sum_fit (s : Finset ι) (hd : s.card ≤ d+1) {f : ι → K[X]}
    (h : ∀ i ∈ s, v.Fits (f i) r) :
    v.Fits (∑ i ∈ s, f i) (r + d * v.H) := by
  apply v.of_modes
  · intro h0 i
    rw [finsetSum_coeff, h0,mul_zero,add_zero]
    exact v.sum_ultra h0 fun j hj => (h j hj).coeff _
  · intro h1 t
    rw [h1,mul_one,exp_add,mul_comm]
    calc
      _ ≤ ∑ i ∈ t, ∑ j ∈ s, v.av ((f j).coeff i) :=
        sum_le_sum fun i _ => by rw [finsetSum_coeff]; exact v.av.sum_le _ _
      _ ≤ ∑ _ ∈ s, exp r := by
        rw [sum_comm]
        exact sum_le_sum fun j hj => (h j hj).total h1 t
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hd) (add_one_le_exp d)) (exp_pos _).le

namespace Fits

variable {v} (hp : v.Fits p r)
include hp

lemma mono (h : r ≤ s) : v.Fits p s :=
  ⟨fun i => (hp.coeff i).trans (exp_le_exp.mpr h),
    fun h1 t => (hp.total h1 t).trans (exp_le_exp.mpr h)⟩

lemma dominated (h : ∀ i, v.av (q.coeff i) ≤ v.av (p.coeff i)) : v.Fits q r :=
  ⟨fun i => (h i).trans (hp.coeff i),
    fun h1 t => (sum_le_sum fun i _ => h i).trans (hp.total h1 t)⟩

lemma neg : v.Fits (-p) r := hp.dominated (by simp)

lemma add (hq : v.Fits q r) : v.Fits (p+q) (r+v.H) := by
  let f (b : Bool) := if b then p else q
  have hf (b : Bool) : v.Fits (f b) r := by cases b; exact hq; exact hp
  simpa [Fintype.sum_bool, f] using v.sum_fit (d := 1) univ (by simp) (fun i _ => hf i)

lemma sub (hq : v.Fits q r) : v.Fits (p-q) (r+v.H) := by rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma mul (hq : v.Fits q s) : v.Fits (p*q) (r+s) := by
  apply v.of_modes
  · intro h0 i
    rw [coeff_mul]
    exact v.sum_ultra h0 fun t _ => by
      rw [map_mul, exp_add]
      exact mul_le_mul (hp.coeff _) (hq.coeff _) (v.av.nonneg _) (exp_pos _).le
  · intro h1 t
    simp_rw [coeff_mul]
    let u := t.biUnion antidiagonal
    calc
      _ ≤ ∑ i ∈ t, ∑ j ∈ antidiagonal i, v.av (p.coeff j.1 * q.coeff j.2) :=
        sum_le_sum fun _ _ => v.av.sum_le _ _
      _ = ∑ j ∈ u, v.av (p.coeff j.1 * q.coeff j.2) := by
        symm
        refine sum_biUnion ?_
        intro i _ j _ hne
        exact disjoint_left.mpr fun _ hi hj =>
          hne ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
      _ ≤ ∑ j ∈ u.image Prod.fst ×ˢ u.image Prod.snd, v.av (p.coeff j.1 * q.coeff j.2) := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => v.av.nonneg _)
        exact fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h, mem_image_of_mem _ h⟩
      _ ≤ exp (r+s) := by
        simp_rw [sum_product,map_mul]
        rw [← sum_mul_sum, exp_add]
        exact mul_le_mul (hp.total h1 _) (hq.total h1 _)
          (sum_nonneg fun _ _ => v.av.nonneg _) (exp_pos _).le

lemma pow (n : ℕ) : v.Fits (p^n) (n*r) := by
  induction n with
  | zero => simpa using v.one_fit
  | succ n h => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact h.mul hp

end Fits

lemma prod_fit (s : Finset ι) {f : ι → K[X]} {g : ι → ℝ} (h : ∀ i ∈ s, v.Fits (f i) (g i)) :
    v.Fits (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.one_fit
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih (fun j hj => h _ (mem_insert_of_mem hj)))

lemma of_coeff (h : ∀ i, v.av (p.coeff i) ≤ exp r) (hd : p.natDegree ≤ d) :
    v.Fits p (r + d*v.H) := by
  rw [p.as_sum_range]
  exact v.sum_fit _ (by simpa) (fun i _ => v.monomial_fit _ (h i))

lemma taylor_fit (h : ∀ i, v.av (p.coeff i) ≤ exp r) (hd : p.natDegree ≤ d)
    (hs : 0 ≤ s) (ha : v.av a ≤ exp s) :
    v.Fits (taylor a p) (r + d*(s + 2*v.H)) := by
  rw [p.as_sum_range, map_sum,
    show r + d*(s + 2*v.H) = (r+d*(s+v.H)) + d*v.H by ring]
  refine v.sum_fit _ (by simpa) (fun i hi => ?_)
  rw [taylor_monomial]
  refine (v.C_fit (h i)).mul ((((v.X_fit.mono hs).add (v.C_fit ha)).pow i).mono ?_)
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hd))
    (add_nonneg hs v.H_nn)

lemma Fits.taylor_bound {v : Gauge K} (hp : v.Fits p r) (hd : p.natDegree ≤ d)
    (hs : 0 ≤ s) (ha : v.av a ≤ exp s) :
    v.Fits (taylor a p) (r + d*(s + 2*v.H)) :=
  v.taylor_fit hp.coeff hd hs ha

lemma sum_av (s : Finset ι) (hd : s.card ≤ d+1) {f : ι → K} (h : ∀ i ∈ s, v.av (f i) ≤ exp r) :
    v.av (∑ i ∈ s, f i) ≤ exp (r + d*v.H) := by
  simpa [finsetSum_coeff] using (v.sum_fit s hd (fun i hi => v.C_fit (h i hi))).coeff 0

/-- Improvement for the low coefficients by a small translation. -/
lemma close (h : ∀ i, v.av (p.coeff i) ≤ exp r) (hd : p.natDegree ≤ d)
    {l : ℕ} (hz : ∀ i < l, p.coeff i = 0)
    (hs : 0 ≤ s) (ha : v.av a ≤ exp (-s)) (i : ℕ) :
    v.av ((taylor a p).coeff i) ≤ exp (r - ((l:ℝ)-i)*s + 2*d*v.H) := by
  rw [p.as_sum_range, map_sum, finsetSum_coeff,
      show r - ((l:ℝ)-i)*s + 2*d*v.H = (r + (-(((l:ℝ)-i)*s)) + d*v.H) + d*v.H by ring]
  refine v.sum_av _ (by simpa) fun n hn => ?_
  rw [taylor_monomial]
  rcases lt_or_ge n l with hn'|hn'
  · rw [hz n hn', map_zero, zero_mul, coeff_zero, map_zero]; exact (exp_pos _).le
  have hm : ((l:ℝ)-i) ≤ (↑(n-i) : ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show l ≤ n-i+i by omega)
  rw [coeff_C_mul, coeff_X_add_C_pow, map_mul,map_mul,exp_add,exp_add,mul_assoc]
  refine mul_le_mul (h _) (mul_le_mul ?_ ?_ (v.av.nonneg _) (exp_pos _).le)
    (mul_nonneg (v.av.nonneg _) (v.av.nonneg _)) (exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (v.av.nonneg _) ha _).trans ?_
    rw [← exp_nat_mul,mul_neg]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm hs))
  · exact (v.av_choose n i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.lt_succ_iff.mp (mem_range.mp hn)).trans hd)) v.H_nn))

end Gauge
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
