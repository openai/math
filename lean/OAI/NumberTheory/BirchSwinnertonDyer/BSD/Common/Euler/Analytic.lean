module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Analytic properties in absolute convergence

For an Euler product `E` satisfying the uniform bounds `E.Good σ`, the
Euler product and its logarithm are holomorphic in the half-plane
`σ + 1 < re z`. We expand the logarithmic derivative, and bound the series
uniformly on closed sub-half-planes, including bounds that decay if all the
small places have been omitted. This file also treats the log series
with initial prime powers omitted, on a larger half-plane.
-/

public section

noncomputable section

/-!
## Frobenius polynomial API for Euler products

Basic identities on the polynomial side, including bounds on power sums.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Euler

open Polynomial Filter Finset
open scoped Topology

variable {ι : Type*} {E F : Euler ι} {σ τ : ℝ}

/-! ### Reversed polynomial -/

lemma reverse_one {R : Type*} [Semiring R] :
    (1 : Polynomial R).reverse = 1 := by
  simpa using (reverse_add_C (0 : Polynomial R) 1)

lemma reverse_X {R : Type*} [Semiring R] :
    (X : Polynomial R).reverse = 1 := by
  simpa only [one_mul, reverse_one] using (reverse_mul_X (1 : Polynomial R))

lemma reverse_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (x : R) :
    (X - C x).reverse = 1 - C x * X := by
  rw [sub_eq_add_neg, ← map_neg, reverse_add_C, reverse_X]
  simp [sub_eq_add_neg]

lemma eval_reverse_eq_prod {R : Type*} [Field R] {P : Polynomial R}
    (h : P.Monic) (hs : P.Splits) (t : R) :
    P.reverse.eval t = (P.roots.map (fun x => 1 - x * t)).prod := by
  conv_lhs => rw [hs.eq_prod_roots_of_monic h]
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | empty => simp [reverse_one]
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C,
      eval_mul, ih]
    simp

/-! ### Traces and reality -/

lemma tr_zero (E : Euler ι) (v : ι) : E.tr v 0 = (E v).natDegree := by
  simp [tr, (IsAlgClosed.splits (E v)).natDegree_eq_card_roots]

lemma tr_one (E : Euler ι) (v : ι) : E.tr v 1 = (E v).roots.sum := by
  simp [tr]

lemma one_tr (v : ι) (n : ℕ) : (1 : Euler ι).tr v n = 0 := by
  simp [tr]

lemma tr_mul {v : ι} (hE : E v ≠ 0) (hF : F v ≠ 0) (n : ℕ) :
    (E * F).tr v n = E.tr v n + F.tr v n := by
  simp [tr, roots_mul (mul_ne_zero hE hF)]

lemma IsReal.one : (1 : Euler ι).IsReal := fun _ => by simp

lemma IsReal.mul (hE : E.IsReal) (hF : F.IsReal) : (E * F).IsReal :=
  fun v => by simp [hE v, hF v]

lemma IsReal.pow (hE : E.IsReal) (n : ℕ) : (E ^ n).IsReal :=
  fun v => by simp [hE v]

lemma IsReal.roots (hE : E.IsReal) (v : ι) :
    (E v).roots.map (starRingEnd ℂ) = (E v).roots := by
  rw [← Splits.roots_map (IsAlgClosed.splits _), hE v]

lemma IsReal.conj_tr (hE : E.IsReal) (v : ι) (n : ℕ) :
    starRingEnd ℂ (E.tr v n) = E.tr v n := by
  unfold tr
  conv_rhs => rw [← hE.roots v]
  simp [map_multiset_sum]

lemma without_apply (E : Euler ι) (S : Set ι) (v : ι) [Decidable (v ∈ S)] :
    E.without S v = if v ∈ S then 1 else E v := by
  by_cases h : v ∈ S <;> simp [without, h]

lemma IsReal.without (hE : E.IsReal) (S : Set ι) : (E.without S).IsReal := by
  classical
  intro v
  rw [without_apply]; split
  · exact Polynomial.map_one _
  · exact hE v

variable [Base ι]

lemma one_lt_q (v : ι) : 1 < (q v : ℝ) := by exact_mod_cast Base.one_lt v

lemma q_pos (v : ι) : 0 < (q v : ℝ) := lt_trans zero_lt_one (one_lt_q v)

lemma two_le_q (v : ι) : 2 ≤ (q v : ℝ) := by
  exact_mod_cast Nat.succ_le_iff.mpr (Base.one_lt v)

/-! ### Local bounds -/

lemma Good.mono (hE : E.Good σ) (h : σ ≤ τ) : E.Good τ :=
  ⟨hE.monic, fun v x hx => (hE.root_le v x hx).trans
    (Real.rpow_le_rpow_of_exponent_le (one_lt_q v).le h), hE.degree_bdd⟩

lemma Good.one : (1 : Euler ι).Good σ where
  monic _ := monic_one
  root_le := by simp
  degree_bdd := ⟨0, by simp⟩

lemma Good.ne_zero (hE : E.Good σ) (v : ι) : E v ≠ 0 := (hE.monic v).ne_zero

lemma Good.mul (hE : E.Good σ) (hF : F.Good σ) : (E * F).Good σ where
  monic v := (hE.monic v).mul (hF.monic v)
  root_le v x hx := by
    rw [Pi.mul_apply, roots_mul (mul_ne_zero (hE.ne_zero _) (hF.ne_zero _)),
      Multiset.mem_add] at hx
    exact hx.elim (hE.root_le v x) (hF.root_le v x)
  degree_bdd := by
    obtain ⟨d, hd⟩ := hE.degree_bdd
    obtain ⟨e, he⟩ := hF.degree_bdd
    exact ⟨d + e, fun v => natDegree_mul_le.trans (add_le_add (hd v) (he v))⟩

lemma Good.pow (hE : E.Good σ) (n : ℕ) : (E ^ n).Good σ := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hE

lemma Good.prod {α : Type*} (S : Finset α) {E : α → Euler ι}
    (h : ∀ i ∈ S, (E i).Good σ) : (∏ i ∈ S, E i).Good σ := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact .one
  | insert i S hi ih =>
    rw [prod_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma Good.of_dvd (hF : F.Good σ) (hm : ∀ v, (E v).Monic)
    (hd : ∀ v, E v ∣ F v) : E.Good σ where
  monic := hm
  root_le v x hx := by
    apply hF.root_le
    obtain ⟨p, hp⟩ := hd v
    rw [hp, roots_mul (hp ▸ hF.ne_zero v), Multiset.mem_add]
    exact .inl hx
  degree_bdd := by
    obtain ⟨d, h⟩ := hF.degree_bdd
    exact ⟨d, fun v => (natDegree_le_of_dvd (hd v) (hF.ne_zero v)).trans (h v)⟩

lemma Good.without (hE : E.Good σ) (S : Set ι) : (E.without S).Good σ := by
  classical
  apply hE.of_dvd
  · intro v
    rw [without_apply]
    split
    · exact monic_one
    · exact hE.monic v
  · intro v
    rw [without_apply]
    split <;> simp

lemma Good.norm_tr_le (hE : E.Good σ) (v : ι) (n : ℕ) :
    ‖E.tr v n‖ ≤ (E v).natDegree * ((q v : ℝ) ^ σ) ^ n := by
  apply (norm_multiset_sum_le _).trans
  rw [Multiset.map_map]
  refine (Multiset.sum_map_le_sum_map _ (fun _ => ((q v : ℝ) ^ σ) ^ n) ?_).trans ?_
  · intro x hx
    simpa using pow_le_pow_left₀ (norm_nonneg x) (hE.root_le v x hx) n
  · simp [(IsAlgClosed.splits (E v)).natDegree_eq_card_roots]

/-! ### Multiplicativity of finite products -/

theorem D_mul (E F : Euler ι) (v : ι) (z : ℂ) :
    (E * F).D v z = E.D v z * F.D v z := by
  rw [D, Pi.mul_apply, reverse_mul_of_domain, eval_mul]
  rfl

theorem D_one (v : ι) (z : ℂ) : (1 : Euler ι).D v z = 1 := by
  simp [D, reverse_one]

theorem DS_mul (E F : Euler ι) (S : Finset ι) (z : ℂ) :
    (E * F).DS S z = E.DS S z * F.DS S z := by
  simp [DS, D_mul, prod_mul_distrib]

theorem DS_one (S : Finset ι) (z : ℂ) : (1 : Euler ι).DS S z = 1 := by
  simp [DS, D_one]

theorem D_without (E : Euler ι) (S : Set ι) (v : ι) [Decidable (v ∈ S)] (z : ℂ) :
    (E.without S).D v z = if v ∈ S then 1 else E.D v z := by
  rw [D, without_apply]
  split
  · rw [reverse_one, eval_one]
  · rfl

theorem DS_insert [DecidableEq ι] (E : Euler ι) {v : ι} {S : Finset ι} (hv : v ∉ S)
    (z : ℂ) : E.DS (insert v S) z = E.D v z * E.DS S z :=
  prod_insert hv

theorem DS_sdiff [DecidableEq ι] (E : Euler ι) {S T : Finset ι} (h : S ⊆ T) (z : ℂ) :
    E.DS (T \ S) z * E.DS S z = E.DS T z :=
  prod_sdiff h

/-- Express an inverse local factor as a product of linear factors. -/
theorem D_eq_prod {v : ι} (h : (E v).Monic) (z : ℂ) :
    E.D v z = ((E v).roots.map (fun x => 1 - x * (q v : ℂ) ^ (-z))).prod := by
  exact eval_reverse_eq_prod h (IsAlgClosed.splits _) _

end BSD.Common.Euler

/-!
## Local logarithm

For `E.Good σ`, the inverse local factor `D` has a strictly larger
zero-free half-plane (`σ < re z`) than the global half-plane
of absolute convergence (`σ + 1 < re z`). We compute the local
logarithm there by summing the powers of the roots, and deduce positivity
on the real ray in the case of real polynomials.
-/

namespace BSD.Common.Euler

open Polynomial Filter Finset
open scoped Topology

variable {ι : Type*} {E F : Euler ι} {σ τ : ℝ}
open scoped ComplexOrder
variable [Base ι] {z : ℂ}

private theorem roots_log_sum (b : ℂ) (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x * b‖ < 1) :
    HasSum (fun n : ℕ => ((s.map (· ^ (n + 1))).sum * b ^ (n + 1)) / (n + 1))
      ((s.map fun x => -Complex.log (1 - x * b)).sum) ∧
    Complex.exp (-((s.map fun x => -Complex.log (1 - x * b)).sum)) =
      (s.map fun x => 1 - x * b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    have hb : HasSum (fun n : ℕ => (x ^ (n + 1) * b ^ (n + 1)) / (n + 1))
        (-Complex.log (1 - x * b)) := by
      simpa [mul_pow] using (hasSum_nat_add_iff' 1).mpr
        (Complex.hasSum_taylorSeries_neg_log h.1)
    have hne : 1 - x * b ≠ 0 := sub_ne_zero.mpr (by
      intro e
      simpa [← e] using h.1)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, add_mul, add_div]
    refine ⟨hb.add (ih h.2).1, ?_⟩
    rw [neg_add, Complex.exp_add, neg_neg, Complex.exp_log hne, (ih h.2).2]

lemma norm_q_cpow_neg (v : ι) (z : ℂ) :
    ‖(q v : ℂ) ^ (-z)‖ = (q v : ℝ) ^ (-z.re) :=
  Complex.norm_natCast_cpow_of_pos (Nat.lt_trans Nat.zero_lt_one (Base.one_lt v)) (-z)

lemma conj_q_cpow (v : ι) (z : ℂ) :
    starRingEnd ℂ ((q v : ℂ) ^ z) = (q v : ℂ) ^ (starRingEnd ℂ z) := by
  simpa using (Complex.conj_cpow (q v) (starRingEnd ℂ z) (by simp [Real.pi_ne_zero.symm])).symm

lemma IsReal.conj_logTerm (h : E.IsReal) (v : ι) (n : ℕ) (z : ℂ) :
    starRingEnd ℂ (E.logTerm v n z) = E.logTerm v n (starRingEnd ℂ z) := by
  simp [logTerm, h.conj_tr, conj_q_cpow]

lemma IsReal.conj_logLocal (h : E.IsReal) (v : ι) (z : ℂ) :
    starRingEnd ℂ (E.logLocal v z) = E.logLocal v (starRingEnd ℂ z) := by
  simp [logLocal, Complex.conj_tsum, h.conj_logTerm]

lemma exp_pos_of_real (h : starRingEnd ℂ z = z) : 0 < Complex.exp z := by
  rw [← Complex.conj_eq_iff_re.mp h, ← Complex.ofReal_exp]
  exact_mod_cast Real.exp_pos z.re

namespace Good

variable (hE : E.Good σ)
include hE

lemma norm_root_mul_lt (hz : σ < z.re) (v : ι) :
    ∀ x ∈ (E v).roots, ‖x * (q v : ℂ) ^ (-z)‖ < 1 := by
  intro x hx
  rw [norm_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hE.root_le v x hx) (norm_nonneg _)) ?_
  rw [norm_q_cpow_neg, ← Real.rpow_add (q_pos v)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_q v) (by linarith)

lemma hasSum_logLocal (hz : σ < z.re) (v : ι) :
    HasSum (fun n => E.logTerm v n z) (E.logLocal v z) :=
  (roots_log_sum _ _ (hE.norm_root_mul_lt hz v)).1.summable.hasSum

lemma exp_neg_logLocal (hz : σ < z.re) (v : ι) :
    Complex.exp (-E.logLocal v z) = E.D v z := by
  let h := roots_log_sum _ _ (hE.norm_root_mul_lt hz v)
  rw [(hE.hasSum_logLocal hz v).unique h.1, h.2, D_eq_prod (hE.monic _)]

lemma exp_logLocal (hz : σ < z.re) (v : ι) :
    Complex.exp (E.logLocal v z) = (E.D v z)⁻¹ := by
  rw [← hE.exp_neg_logLocal hz, Complex.exp_neg, inv_inv]

lemma D_ne_zero (hz : σ < z.re) (v : ι) : E.D v z ≠ 0 :=
  hE.exp_neg_logLocal hz v ▸ Complex.exp_ne_zero _

lemma DS_ne_zero (hz : σ < z.re) (S : Finset ι) : E.DS S z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hE.D_ne_zero hz _

lemma D_pos (hr : E.IsReal) {x : ℝ} (hx : σ < x) (v : ι) : 0 < E.D v x := by
  rw [← hE.exp_neg_logLocal (show σ < (x : ℂ).re from hx)]
  exact exp_pos_of_real (by simp [hr.conj_logLocal])

lemma DS_pos (hr : E.IsReal) {x : ℝ} (hx : σ < x) (S : Finset ι) : 0 < E.DS S x :=
  prod_pos fun v _ => hE.D_pos hr hx v

lemma log_norm_D (hz : σ < z.re) (v : ι) :
    Real.log ‖E.D v z‖ = -(E.logLocal v z).re := by
  rw [← hE.exp_neg_logLocal hz, Complex.norm_exp, Real.log_exp, Complex.neg_re]

end Good

lemma IsReal.conj_D (hE : E.Good σ) (hr : E.IsReal) (v : ι) (z : ℂ) :
    starRingEnd ℂ (E.D v z) = E.D v (starRingEnd ℂ z) := by
  rw [D_eq_prod (hE.monic _), D_eq_prod (hE.monic _)]
  conv_rhs => rw [← hr.roots v]
  simp [map_multiset_prod, conj_q_cpow]

end BSD.Common.Euler

/-!
## Normal convergence of Euler logarithms

A single majorant works for both the log series and its differentiated
series. We also record convergence for tails (e.g. `k=1` omits the first
powers of primes, moving the half-plane to `σ + 1/2`).
-/

namespace BSD.Common.Euler

open Polynomial Filter Finset
open scoped Topology

variable {ι : Type*} {E F : Euler ι} {σ τ : ℝ}

variable [Base ι] {z : ℂ} {t : ℝ}

/-- A common majorant per unit local degree in `σ + t ≤ re z`. -/
@[expose] def majorant (t : ℝ) (v : ι) (n : ℕ) : ℝ :=
  ((q v : ℝ) ^ (-t)) ^ (n + 1) * (1 + Real.log (q v))

lemma log_q_pos (v : ι) : 0 < Real.log (q v) := Real.log_pos (one_lt_q v)

lemma majorant_nonneg (t : ℝ) (v : ι) (n : ℕ) : 0 ≤ majorant t v n :=
  mul_nonneg (by positivity) (add_nonneg zero_le_one (log_q_pos v).le)

lemma summable_majorant_row {k : ℕ} (ht : 1 < t * (k + 1)) :
    Summable (fun v : ι => majorant t v k) := by
  let r : ℝ := t * (k + 1)
  obtain ⟨u, hu, hur⟩ := exists_between (show 1 < r from ht)
  refine Summable.of_nonneg_of_le (fun v => majorant_nonneg t v k) ?_
    ((Base.summable (ι := ι) ht).add ((Base.summable hu).div_const (r - u)))
  intro v
  have hq := q_pos v
  unfold majorant
  rw [← Real.rpow_mul_natCast hq.le]
  push_cast
  rw [neg_mul, mul_add, mul_one]
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_rpow_div hq.le (sub_pos.mpr hur)) (by positivity))
  rw [← mul_div_assoc, ← Real.rpow_add hq]
  rw [show -(t * (↑k + 1)) + (r - u) = -u by unfold r; ring]

lemma summable_majorant_tail {k : ℕ} (ht : 1 < t * (k + 1)) :
    Summable (fun i : ι × ℕ => majorant t i.1 (i.2 + k)) := by
  have ht0 : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans ht) (by positivity)
  have hgeo := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-t))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa))
  refine Summable.of_nonneg_of_le (fun i => majorant_nonneg t _ _) ?_
    ((summable_majorant_row (ι := ι) ht).mul_of_nonneg hgeo
      (fun v => majorant_nonneg t v k) (fun n => pow_nonneg (by positivity) n))
  intro i
  rw [show majorant t i.1 (i.2 + k) =
      majorant t i.1 k * ((q i.1 : ℝ) ^ (-t)) ^ i.2 by
    unfold majorant; rw [add_assoc, pow_add]; ring]
  apply mul_le_mul_of_nonneg_left _ (majorant_nonneg _ _ _)
  exact pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_q _) (neg_nonpos.mpr ht0.le)) _

lemma summable_majorant (ht : 1 < t) :
    Summable (fun i : ι × ℕ => majorant t i.1 i.2) :=
  summable_majorant_tail (k := 0) (by simpa)

lemma majorant_shift_le {u t : ℝ} (htu : t ≤ u) (v : ι) (n : ℕ) :
    majorant u v n ≤ majorant t v n * (q v : ℝ) ^ (t - u) := by
  apply le_trans (b := majorant t v n * ((q v : ℝ) ^ (t - u)) ^ (n + 1))
  · unfold majorant
    rw [mul_right_comm, ← mul_pow, ← Real.rpow_add (q_pos v), show -t+(t-u) = -u by ring]
  · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_lt_q v).le (by linarith)) (by omega))
      (majorant_nonneg _ _ _)

namespace Good

variable (hE : E.Good σ)
include hE

lemma norm_tr_mul_le (hz : σ + t ≤ z.re) (v : ι) (n : ℕ)
    {d : ℕ} (hd : (E v).natDegree ≤ d) :
    ‖E.tr v n * ((q v : ℂ) ^ (-z)) ^ n‖ ≤ d * ((q v : ℝ) ^ (-t)) ^ n := by
  rw [norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (hE.norm_tr_le _ _) (norm_nonneg _))
  rw [norm_pow, norm_q_cpow_neg, mul_assoc, ← mul_pow, ← Real.rpow_add (q_pos _)]
  gcongr
  · exact (one_lt_q v).le
  · linarith

lemma norm_logTerm_le (hz : σ + t ≤ z.re) (v : ι) (n : ℕ)
    {d : ℕ} (hd : (E v).natDegree ≤ d) :
    ‖E.logTerm v n z‖ ≤ d * majorant t v n := by
  rw [logTerm, norm_div]
  apply le_trans (div_le_self (norm_nonneg _) (by
    rw [← Nat.cast_add_one, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n))
  apply (hE.norm_tr_mul_le hz v _ hd).trans
  rw [majorant, ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by linarith [log_q_pos v])

lemma norm_negDerivTerm_le (hz : σ + t ≤ z.re) (v : ι) (n : ℕ)
    {d : ℕ} (hd : (E v).natDegree ≤ d) :
    ‖E.negDerivTerm v n z‖ ≤ d * majorant t v n := by
  rw [negDerivTerm, norm_mul, majorant, ← mul_assoc]
  apply mul_le_mul (hE.norm_tr_mul_le hz v _ hd) _ (norm_nonneg _) (by positivity)
  rw [Complex.norm_real, Real.norm_of_nonneg (log_q_pos v).le]
  linarith

lemma summable_logTerm (hz : σ + 1 < z.re) :
    Summable (fun i : ι × ℕ => E.logTerm i.1 i.2 z) := by
  obtain ⟨d, hd⟩ := hE.degree_bdd
  apply ((summable_majorant (t := z.re - σ) (ι := ι) (by linarith)).mul_left (d:ℝ)).of_norm_bounded
  intro i
  exact hE.norm_logTerm_le (by linarith) i.1 i.2 (hd _)

lemma summable_negDerivTerm (hz : σ + 1 < z.re) :
    Summable (fun i : ι × ℕ => E.negDerivTerm i.1 i.2 z) := by
  obtain ⟨d, hd⟩ := hE.degree_bdd
  apply ((summable_majorant (t := z.re - σ) (ι := ι) (by linarith)).mul_left (d:ℝ)).of_norm_bounded
  intro i
  exact hE.norm_negDerivTerm_le (by linarith) i.1 i.2 (hd _)

lemma hasSum_logL (hz : σ + 1 < z.re) :
    HasSum (fun v => E.logLocal v z) (E.logL z) :=
  (hE.summable_logTerm hz).prod.hasSum

lemma hasSum_logTerm (hz : σ + 1 < z.re) :
    HasSum (fun i : ι × ℕ => E.logTerm i.1 i.2 z) (E.logL z) := by
  rw [show E.logL z = ∑' i : ι × ℕ, E.logTerm i.1 i.2 z from
    (hE.summable_logTerm hz).tsum_prod.symm]
  exact (hE.summable_logTerm hz).hasSum

lemma hasProd_exp (hz : σ + 1 < z.re) :
    HasProd (fun v => (E.D v z)⁻¹) (Complex.exp (E.logL z)) := by
  have h : Tendsto (fun S => ∑ v ∈ S, E.logLocal v z) atTop (𝓝 (E.logL z)) :=
    hE.hasSum_logL hz
  have hz' : σ < z.re := by linarith
  simpa only [HasProd, Complex.exp_sum, hE.exp_logLocal hz'] using! h.cexp

lemma exp_logL (hz : σ + 1 < z.re) : Complex.exp (E.logL z) = E.L z :=
  (hE.hasProd_exp hz).tprod_eq.symm

lemma hasProd_L (hz : σ + 1 < z.re) : HasProd (fun v => (E.D v z)⁻¹) (E.L z) := by
  rw [← hE.exp_logL hz]
  exact hE.hasProd_exp hz

lemma L_ne_zero (hz : σ + 1 < z.re) : E.L z ≠ 0 :=
  hE.exp_logL hz ▸ Complex.exp_ne_zero _

lemma log_norm_L (hz : σ + 1 < z.re) : Real.log ‖E.L z‖ = (E.logL z).re := by
  rw [← hE.exp_logL hz, Complex.norm_exp, Real.log_exp]

end Good

open scoped ComplexOrder

lemma IsReal.conj_logL (hr : E.IsReal) (z : ℂ) :
    starRingEnd ℂ (E.logL z) = E.logL (starRingEnd ℂ z) := by
  simp [logL, Complex.conj_tsum, hr.conj_logLocal]

lemma Good.L_pos (hE : E.Good σ) (hr : E.IsReal) {x : ℝ} (hx : σ + 1 < x) :
    0 < E.L x := by
  rw [← hE.exp_logL (show σ + 1 < (x : ℂ).re from hx)]
  exact exp_pos_of_real (by simp [hr.conj_logL])

lemma Good.summable_norm_sub (hE : E.Good σ) (hz : σ + 1 < z.re) :
    Summable (fun v => ‖(E.D v z)⁻¹ - 1‖) := by
  have h := (hE.hasSum_logL hz).summable
  apply Summable.norm
  refine (h.norm.mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [h.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
    with v hv
  rw [← hE.exp_logLocal (by linarith : σ < z.re)]
  apply Complex.norm_exp_sub_one_le
  exact (mem_ball_zero_iff.mp hv).le

lemma Good.L_mul (hE : E.Good σ) (hF : F.Good σ) (hz : σ + 1 < z.re) :
    (E * F).L z = E.L z * F.L z := by
  apply ((hE.mul hF).hasProd_L hz).unique
  simpa only [D_mul, mul_inv] using (hE.hasProd_L hz).mul (hF.hasProd_L hz)

lemma L_one (z : ℂ) : (1 : Euler ι).L z = 1 := by simp [L, D_one]

lemma Good.L_without (hE : E.Good σ) (hz : σ + 1 < z.re) (S : Finset ι) :
    (E.without S).L z = E.DS S z * E.L z := by
  classical
  let f (v : ι) := if v ∈ S then E.D v z else 1
  have hf : HasProd f (E.DS S z) := by
    rw [show E.DS S z = ∏ v ∈ S, f v from prod_congr rfl fun v hv => (_root_.ite_eq_left hv).symm]
    exact hasProd_prod_of_ne_finset_one fun v hv => _root_.ite_eq_right hv
  apply ((hE.without _).hasProd_L hz).unique
  convert hf.mul (hE.hasProd_L hz) using 1
  ext v : 1
  have hne := hE.D_ne_zero (by linarith : σ < z.re) v
  by_cases hv : v ∈ S <;> simp [D_without, hv, f, hne]

end BSD.Common.Euler

/-! ## Holomorphy and bounds -/

namespace BSD.Common.Euler

open Polynomial Filter Finset
open scoped Topology

variable {ι : Type*} {E F : Euler ι} {σ τ : ℝ}

variable [Base ι] {z : ℂ} {k : ℕ}

lemma q_cpow (v : ι) (z : ℂ) :
    (q v : ℂ) ^ z = Complex.exp (Real.log (q v) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (q_pos v).ne'),
    Complex.ofReal_log (q_pos v).le, Complex.ofReal_natCast]

lemma analyticAt_D (E : Euler ι) (v : ι) (z : ℂ) :
    AnalyticAt ℂ (E.D v) z := by
  unfold D
  simp_rw [q_cpow]
  exact (analyticAt_const.mul analyticAt_id.neg).cexp.aeval_polynomial (E v).reverse

lemma analyticAt_DS (E : Euler ι) (S : Finset ι) (z : ℂ) :
    AnalyticAt ℂ (E.DS S) z := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold DS; simpa using (analyticAt_const (𝕜 := ℂ) (v := (1:ℂ)) (x := z))
  | insert v S hv ih =>
    rw [funext (E.DS_insert hv)]
    exact (E.analyticAt_D _ _).mul ih

lemma hasDerivAt_logTerm (E : Euler ι) (v : ι) (n : ℕ) (z : ℂ) :
    HasDerivAt (E.logTerm v n) (-E.negDerivTerm v n z) z := by
  unfold logTerm negDerivTerm
  simp_rw [q_cpow, ← Complex.exp_nat_mul]
  have h := (((((hasDerivAt_id' z).neg.const_mul (Real.log (q v) : ℂ)).const_mul
    ((n + 1 : ℕ) : ℂ)).cexp).const_mul (E.tr v (n+1))).div_const (n + 1)
  convert! h using 1
  have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  simp only [Pi.neg_apply]
  field_simp

lemma analyticAt_logTerm (E : Euler ι) (v : ι) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (E.logTerm v n) z :=
  (show DifferentiableOn ℂ _ Set.univ from fun w _ =>
    (E.hasDerivAt_logTerm v n w).differentiableAt.differentiableWithinAt).analyticAt univ_mem

/-- Euler logarithmic series starting with the prime power exponent `k + 1`. -/
@[expose] def tail (E : Euler ι) (k : ℕ) (z : ℂ) :=
  ∑' i : ι × ℕ, E.logTerm i.1 (i.2 + k) z

private theorem hp_mem {a : ℝ} (hz : a < z.re) : {w : ℂ | a < w.re} ∈ 𝓝 z :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

namespace Good

variable (hE : E.Good σ)
include hE

private theorem tail_aux (hz : σ + 1 / (k + 1) < z.re) :
    AnalyticAt ℂ (E.tail k) z ∧
    HasSum (fun i : ι × ℕ => E.negDerivTerm i.1 (i.2 + k) z) (-deriv (E.tail k) z) := by
  obtain ⟨t, ht, htz⟩ := exists_between (show 1 / ((k : ℝ)+1) < z.re - σ by linarith)
  obtain ⟨d, hd⟩ := hE.degree_bdd
  have hsum := (summable_majorant_tail (ι := ι) ((div_lt_iff₀ (by positivity)).mp ht)).mul_left (d:ℝ)
  have ho : IsOpen {w : ℂ | σ + t < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hm := show z ∈ {w : ℂ | σ + t < w.re} from (by simp only [_root_.Set.mem_ofPred_eq]; linarith)
  have hf (i : ι × ℕ) : DifferentiableOn ℂ (E.logTerm i.1 (i.2 + k)) {w | σ + t < w.re} :=
    fun w _ => (E.analyticAt_logTerm _ _ _).differentiableAt.differentiableWithinAt
  have hb (i : ι × ℕ) (w : ℂ) (hw : σ + t < w.re) :=
    hE.norm_logTerm_le hw.le i.1 (i.2 + k) (hd _)
  constructor
  · exact (Complex.differentiableOn_tsum_of_summable_norm hsum hf ho hb).analyticAt (ho.mem_nhds hm)
  · have he (v : ι) (n : ℕ) := (E.hasDerivAt_logTerm v n z).deriv
    simpa only [he, neg_neg] using!
      (Complex.hasSum_deriv_of_summable_norm hsum hf ho hb hm).neg

theorem analyticAt_tail (hz : σ + 1 / (k + 1) < z.re) : AnalyticAt ℂ (E.tail k) z :=
  (hE.tail_aux hz).1

private theorem tail_zero_eq (hz : σ + 1 < z.re) :
    E.tail 0 =ᶠ[𝓝 z] E.logL := by
  filter_upwards [hp_mem hz] with w hw using (hE.hasSum_logTerm hw).tsum_eq

theorem analyticAt_logL (hz : σ + 1 < z.re) : AnalyticAt ℂ E.logL z :=
  (hE.analyticAt_tail (k := 0) (by simpa)).congr (hE.tail_zero_eq hz)

theorem hasSum_negDerivTerm (hz : σ + 1 < z.re) :
    HasSum (fun i : ι × ℕ => E.negDerivTerm i.1 i.2 z) (-deriv E.logL z) := by
  rw [← (hE.tail_zero_eq hz).deriv_eq]
  exact (hE.tail_aux (k := 0) (by simpa)).2

private theorem exp_eq (hz : σ + 1 < z.re) :
    (Complex.exp ∘ E.logL) =ᶠ[𝓝 z] E.L := by
  filter_upwards [hp_mem hz] with w hw using hE.exp_logL hw

theorem analyticAt_L (hz : σ + 1 < z.re) : AnalyticAt ℂ E.L z :=
  (hE.analyticAt_logL hz).cexp.congr (hE.exp_eq hz)

theorem analyticOnNhd_L : AnalyticOnNhd ℂ E.L {z | σ + 1 < z.re} :=
  fun _ hz => hE.analyticAt_L hz

theorem analyticOnNhd_logL : AnalyticOnNhd ℂ E.logL {z | σ + 1 < z.re} :=
  fun _ hz => hE.analyticAt_logL hz

theorem logDeriv_L (hz : σ + 1 < z.re) : logDeriv E.L z = deriv E.logL z := by
  have hh := (hE.analyticAt_logL hz).differentiableAt.hasDerivAt.cexp
  rw [logDeriv_apply, ← (hE.exp_eq hz).deriv_eq]
  rw [Function.comp_def, hh.deriv, ← hE.exp_logL hz]
  field_simp

theorem summable_tr (hz : σ + 1 < z.re) :
    Summable (fun v => E.tr v 1 * (q v : ℂ) ^ (-z)) := by
  simpa [logTerm] using (hE.summable_logTerm hz).prod_symm.prod_factor 0

theorem logL_eq_tail (hz : σ + 1 < z.re) :
    E.logL z = (∑' v, E.tr v 1 * (q v : ℂ) ^ (-z)) + E.tail 1 z := by
  have hs := hE.summable_logTerm hz
  have ht : Summable (fun i : ι × ℕ => E.logTerm i.1 (i.2 + 1) z) :=
    hs.comp_injective (i := fun i : ι × ℕ => (i.1, i.2 + 1)) (by
      rintro ⟨v, n⟩ ⟨w, m⟩; simp)
  rw [tail, ht.tsum_prod, ← (hE.summable_tr hz).tsum_add ht.prod]
  apply tsum_congr
  intro v
  simpa [logLocal, logTerm] using (hs.prod_factor v).tsum_eq_zero_add

end Good

/-! ### Bounds and normalization at infinity -/

/-- Summed majorant; see `summable_majorant_tail` for convergence. -/
@[expose] def bound (ι : Type*) [Base ι] (t : ℝ) (k : ℕ) : ℝ :=
  ∑' i : ι × ℕ, majorant t i.1 (i.2 + k)

theorem bound_nonneg (t : ℝ) (k : ℕ) : 0 ≤ bound ι t k :=
  tsum_nonneg (fun _ => majorant_nonneg _ _ _)

namespace Good

variable (hE : E.Good σ) {d : ℕ} (hd : ∀ v, (E v).natDegree ≤ d) {t : ℝ}
include hE hd

theorem norm_logDeriv_le (ht : 1 < t) (hz : σ + t ≤ z.re) :
    ‖logDeriv E.L z‖ ≤ d * bound ι t 0 := by
  have hz' : σ + 1 < z.re := by linarith
  rw [hE.logDeriv_L hz', ← norm_neg, ← (hE.hasSum_negDerivTerm hz').tsum_eq]
  exact tsum_of_norm_bounded ((summable_majorant ht).hasSum.mul_left (d:ℝ))
    (fun _ => hE.norm_negDerivTerm_le hz _ _ (hd _))

theorem norm_tail_le (ht : 1 < t * (k + 1)) (hz : σ + t ≤ z.re) :
    ‖E.tail k z‖ ≤ d * bound ι t k :=
  tsum_of_norm_bounded ((summable_majorant_tail ht).hasSum.mul_left (d:ℝ))
    (fun _ => hE.norm_logTerm_le hz _ _ (hd _))

theorem norm_logL_le (ht : 1 < t) (hz : σ + t ≤ z.re) :
    ‖E.logL z‖ ≤ d * bound ι t 0 := by
  rw [← (hE.tail_zero_eq (show σ + 1 < z.re by linarith)).eq_of_nhds]
  exact hE.norm_tail_le hd (by simpa) hz

theorem norm_logL_le_exp (ht : 1 < t) {Y u : ℝ}
    (hY : ∀ v, E v = 1 ∨ Y ≤ Real.log (q v))
    (hu : 0 ≤ u) (hz : σ + (t + u) ≤ z.re) :
    ‖E.logL z‖ ≤ d * bound ι t 0 * Real.exp (-Y * u) := by
  rw [← (hE.hasSum_logTerm (show σ + 1 < z.re by linarith)).tsum_eq]
  refine tsum_of_norm_bounded
    (((summable_majorant ht).hasSum.mul_left (d:ℝ)).mul_right (Real.exp (-Y * u))) ?_
  rintro ⟨v, n⟩
  change ‖E.logTerm v n z‖ ≤ d * majorant t v n * Real.exp (-Y * u)
  rcases hY v with hv | hv
  · have hn := majorant_nonneg t v n
    rw [show E.logTerm v n z = 0 by simp [logTerm, tr, hv], norm_zero]
    positivity
  apply (hE.norm_logTerm_le hz v n (hd v)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (majorant_shift_le (show t ≤ t + u by linarith) v n).trans
  apply mul_le_mul_of_nonneg_left _ (majorant_nonneg _ _ _)
  rw [Real.rpow_def_of_pos (q_pos v), Real.exp_le_exp]
  nlinarith

theorem norm_logL_without_le (S : Set ι) (ht : 1 < t) (hz : σ + t ≤ z.re) :
    ‖(E.without S).logL z‖ ≤ d * bound ι t 0 := by
  classical
  refine (hE.without S).norm_logL_le (fun v => ?_) ht hz
  rw [without_apply]
  split
  · simp
  · exact hd v

theorem norm_logL_without_le_exp (S : Set ι) (ht : 1 < t) {Y u : ℝ}
    (hY : ∀ v ∉ S, Y ≤ Real.log (q v))
    (hu : 0 ≤ u) (hz : σ + (t + u) ≤ z.re) :
    ‖(E.without S).logL z‖ ≤ d * bound ι t 0 * Real.exp (-Y * u) := by
  classical
  refine (hE.without S).norm_logL_le_exp (fun v => ?_) ht (fun v => ?_) hu hz
  · rw [without_apply]
    split
    · simp
    · exact hd v
  · by_cases h : v ∈ S
    · left; rw [without_apply, _root_.ite_eq_left h]
    · exact .inr (hY v h)

omit hd

theorem tendsto_logL : Tendsto E.logL (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨d, hd⟩ := hE.degree_bdd
  have ht := tendsto_atTop_add_const_right (comap Complex.re atTop) (-(σ + 2)) tendsto_comap
  let c := -Real.log 2
  have hc : c < 0 := neg_lt_zero.mpr (Real.log_pos (by norm_num))
  have hs := (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg hc)).const_mul
    (d * bound ι 2 0)
  rw [mul_zero] at hs
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with z hz
  exact hE.norm_logL_le_exp hd (by norm_num : (1:ℝ) < 2)
    (fun v => .inr (Real.log_le_log (by norm_num) (two_le_q v))) hz (by linarith)

theorem tendsto_L : Tendsto E.L (comap Complex.re atTop) (𝓝 1) := by
  rw [← Complex.exp_zero]
  refine hE.tendsto_logL.cexp.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (σ + 1))]
    with z hz using hE.exp_logL hz

theorem tendsto_logL_real : Tendsto (fun x : ℝ => E.logL x) atTop (𝓝 0) :=
  hE.tendsto_logL.comp (tendsto_comap_iff.mpr tendsto_id)

theorem tendsto_L_real : Tendsto (fun x : ℝ => E.L x) atTop (𝓝 1) :=
  hE.tendsto_L.comp (tendsto_comap_iff.mpr tendsto_id)

end Good

end BSD.Common.Euler

end OAI.NumberTheory.BirchSwinnertonDyer
