module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Bags
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Finset Real

/-!
Counting basis elements. The exact asymptotic constant is not needed, so we
use interleaving to get near-regular growth from a coarse exponential upper bound.
-/

private def dil {k : ℕ} (i : Fin k) (l : Multiset ℕ) :=
  l.map (fun j => k*j + i.val)

private lemma dil_energy {k : ℕ} (i : Fin k) (l : Multiset ℕ) :
    energy (dil i l) ≤ k * energy l := by
  unfold dil
  induction l using Multiset.induction_on with
  | empty => simp
  | cons j l ih =>
    rw [Multiset.map_cons, energy_cons, energy_cons, mul_add, mul_add, mul_one]
    omega

private lemma dil_count {k : ℕ} (i s : Fin k) (l : Multiset ℕ) (j : ℕ) :
    (dil s l).count (k*j+i.val) = if s = i then l.count j else 0 := by
  have hk : 0 < k := i.pos
  unfold dil
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    have H : k*j+i.val = k*a+s.val ↔ j = a ∧ s = i := by
      constructor
      · intro h
        have := congrArg (· / k) h
        simp [Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt s.isLt] at this
        subst j
        exact ⟨rfl, Fin.ext (by omega)⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.count_cons]
    simp only [H]
    split_ifs <;> omega

lemma N_interleave (k e : ℕ) : N e ^ k ≤ N (k^2 * e) := by
  let F (f : Fin k → States e) := ∑ i, dil i (f i).val
  have E (f : Fin k → States e) : energy (F f) ≤ k^2 * e := by
    rw [show energy (F f) = _ from map_sum ..]
    refine (sum_le_sum fun i _ => (dil_energy ..).trans
      (Nat.mul_le_mul_left _ (f i).property)).trans ?_
    simp [sq, mul_assoc]
  have count (f : Fin k → States e) (i : Fin k) (j : ℕ) :
      (F f).count (k*j+i.val) = (f i).val.count j := by
    rw [show (F f).count (k*j+i.val) = ∑ s, (dil s (f s).val).count (k*j+i.val) from Multiset.count_sum]
    simp [dil_count]
  rw [show N e ^ k = Fintype.card (Fin k → States e) by simp [N]]
  refine Fintype.card_le_of_injective (fun f => ⟨F f, E f⟩) ?_
  intro f g h
  have h' : F f = F g := congrArg Subtype.val h
  funext i
  ext j
  rw [← count, ← count, h']

lemma N_one : 1 < N 1 := by
  let a : States 1 := ⟨0, by simp⟩
  let b : States 1 := ⟨part 1, by simp⟩
  have : Nontrivial (States 1) := ⟨a,b,fun h =>
    (by simpa [a,b] using congrArg (fun l : States 1 => energy l.val) h)⟩
  exact Fintype.one_lt_card

private lemma sum_count_le (l : Multiset ℕ) (e : ℕ) :
    ∑ i : Fin e, (i.val + 1) * l.count i.val ≤ energy l := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i+1) * l.count i)]
  induction l using Multiset.induction_on with
  | empty => simp
  | cons j l ih =>
    simp only [Multiset.count_cons, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
      sum_ite_eq', energy_cons]
    split <;> omega

private lemma partition_bound {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (e : ℕ) :
    N e * q^e ≤ ∏ i : Fin e, ∑ j : Fin (e+1), (q ^ (i.val+1)) ^ j.val := by
  rw [Fintype.prod_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map (counts e))) (fun _ _ _ => by positivity))
  rw [sum_map, show (N e : ℝ) * q^e = ∑ _l : States e, q^e by simp [N]]
  apply sum_le_sum
  intro l _
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_of_le_one q0 q1 ((sum_count_le l.val e).trans l.property)

private def ratio (n i : ℕ) : ℝ := (n + (i + 1)) / (i + 1 : ℝ)

private lemma ratio_pos (n i : ℕ) : 0 < ratio n i := by unfold ratio; positivity

private lemma prod_ratio (n e : ℕ) :
    ∏ i ∈ range e, ratio n i = (n+e).choose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prod_range_succ, ih, ratio, ← mul_div_assoc, div_eq_iff (by positivity),
      ← add_assoc, mul_comm (↑((n+e).choose e) : ℝ)]
    exact_mod_cast Nat.add_one_mul_choose_eq (n+e) e

private lemma telescope (n e : ℕ) :
    ∏ i ∈ range e, (ratio n i / ratio n (n+i)) ≤ (4:ℝ)^n := by
  rw [prod_div_distrib, div_le_iff₀ (prod_pos fun _ _ => ratio_pos ..)]
  calc
    _ ≤ ∏ i ∈ range (n+e), ratio n i := by
      rw [prod_ratio, prod_ratio, ← Nat.choose_symm_add (a := n) (b := e),
        ← Nat.choose_symm_add (a := n) (b := n+e)]
      exact_mod_cast Nat.choose_le_choose n (by omega : n+e ≤ n+(n+e))
    _ ≤ _ := by
      rw [prod_range_add, prod_ratio, ← two_mul]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => (ratio_pos ..).le)
      exact_mod_cast Nat.centralBinom_le_four_pow n

private lemma geo_le {n : ℕ} (hn : 0 < n) (i e : ℕ) :
    ∑ j : Fin e, (exp (-2 / n) ^ (i+1)) ^ j.val ≤ ratio n i / ratio n (n+i) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (exp (-2 / n) ^ (i+1)) ^ j)]
  let x : ℝ := (i+1 : ℝ) / n
  have hx : 0 < x := by unfold x; positivity
  let q := exp (-2 / n) ^ (i+1)
  have hq : 0 < q := by unfold q; positivity
  have hle : q ≤ 1 / (x+1)^2 := calc
    _ = 1 / (exp x)^2 := by
      rw [one_div, ← exp_nat_mul, ← exp_neg]
      unfold q x
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _)
  have hq' : q < 1 :=
    hle.trans_lt (by rw [div_lt_one (by positivity)]; nlinarith)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hq')
  rw [geom_sum_mul_neg]
  calc
    _ ≤ (1:ℝ) := sub_le_self _ (by positivity)
    _ = (ratio n i / ratio n (n+i)) * (1 - 1/(x+1)^2) := by
      unfold ratio x
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
        (div_pos (ratio_pos ..) (ratio_pos ..)).le

lemma N_log_bound {n : ℕ} (hn : 0 < n) :
    log (N (n^2)) ≤ n * (log 4 + 2) := by
  have h : N (n^2) * exp (-2 / n) ^ (n^2) ≤ (4:ℝ)^n := by
    refine (partition_bound (exp_pos _).le ?_ _).trans ?_
    · exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    · refine (prod_le_prod₀ ?_ (fun (i : Fin (n^2)) _ => geo_le hn i (n^2+1))).trans ?_
      · intros; apply sum_nonneg; intros; positivity
      rw [Fin.prod_univ_eq_prod_range (fun i => ratio n i / ratio n (n+i))]
      exact telescope ..
  have := N_pos (n^2)
  have h' := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp] at h'
  push_cast at h'
  have he : (n:ℝ)^2 * (-2 / n) = -(n*2) := by field_simp
  linarith

open Filter

lemma exists_rate : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => log (N (n^2)) / n) atTop (nhds c) := by
  let f (n : ℕ) := log (N (n^2)) / n
  have hb : BddAbove (Set.range f) := by
    refine ⟨log 4 + 2, ?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : 0 < n
    · exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
        ((N_log_bound hn).trans_eq (mul_comm ..))
    · have : n = 0 := by omega
      simp [this, f]
      positivity
  have h1 : 0 < f 1 := by
    simpa [f] using log_pos (by exact_mod_cast N_one : (1:ℝ) < N 1)
  have hc := h1.trans_le (le_ciSup hb 1)
  refine ⟨_,hc,tendsto_order.mpr ⟨?_,fun _ h =>
    Eventually.of_forall fun n => (le_ciSup hb n).trans_lt h⟩⟩
  intro a ha
  obtain ⟨k,h⟩ : ∃ k, max a 0 < f k := by
    by_contra! h
    exact (max_lt ha hc).not_ge (ciSup_le h)
  obtain ⟨ha',h0⟩ := max_lt_iff.mp h
  have hk : 0 < k := by cases k with
    | zero => simp [f] at h0
    | succ => omega
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop (R := ℝ)
    (eventually_gt_atTop (f k * k / (f k - a)))] with n hn hnk
  have hnk' := (div_lt_iff₀ (by linarith : 0 < f k - a)).mp hnk
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  have := N_pos (k^2)
  calc
    _ < f k * (n-k : ℝ) := by linarith
    _ ≤ f k * (k * (n/k : ℕ) : ℝ) := by
      have : (n:ℝ) < k * ((n/k : ℕ)+1 : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hk
      exact mul_le_mul_of_nonneg_left (by linarith) h0.le
    _ = log ((N (k^2) : ℝ) ^ (n/k)) := by
      rw [log_pow]
      unfold f
      field_simp
    _ ≤ _ := log_le_log (by positivity) (by
      exact_mod_cast (N_interleave (n/k) (k^2)).trans (N_mono (by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _)))

end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
