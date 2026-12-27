module
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Coefficients of a product of quadratic Euler factors

Use convolution of two completely multiplicative functions from Satake
parameters. Hecke identity by an explicit gcd bijection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blend

open Finset

variable (u v : ℕ →*₀ ℂ)

def coeff (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, u x.1 * v x.2

@[simp] theorem zero : coeff u v 0 = 0 := by simp [coeff]
@[simp] theorem one : coeff u v 1 = 1 := by simp [coeff]

theorem prime {q : ℕ} (hq : q.Prime) : coeff u v q = u q + v q := by
  rw [coeff, Nat.sum_divisorsAntidiagonal (fun x y => u x * v y), hq.divisors]
  simp [Ne.symm hq.ne_one, Nat.div_self hq.pos, add_comm]

private def toUV (x : (ℕ × ℕ) × ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  let e := x.1.2.gcd x.2.1
  ⟨e, x.1.1 * (x.2.1 / e), (x.1.2/e) * x.2.2⟩

private def ofUV (n d : ℕ) (y : Σ _ : ℕ, ℕ × ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  let i := (n / y.1).gcd y.2.1
  let b := y.2.1 / i
  ((i, n / i), y.1 * b, d / (y.1 * b))

private theorem to_trip (i a b l e : ℕ) (he : 0 < e) (h : a.Coprime b) :
    toUV ((i, e*a), e*b, l) = ⟨e, i*b, a*l⟩ := by
  simp only [toUV, Nat.gcd_mul_left, h.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ he]

private theorem of_trip (i a b l e : ℕ) (hi : 0 < i) (hb : 0 < b)
    (he : 0 < e) (h : a.Coprime b) :
    ofUV (i*(e*a)) (e*b*l) ⟨e, i*b, a*l⟩ = ((i, e*a), e*b, l) := by
  have hdiv : i*(e*a) / e = i*a := by rw [mul_left_comm, Nat.mul_div_cancel_left _ he]
  simp only [ofUV, hdiv, Nat.gcd_mul_left, h.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hi, Nat.mul_div_cancel_left _ (Nat.mul_pos he hb)]

private def src (n d : ℕ) :=
  n.divisorsAntidiagonal ×ˢ d.divisorsAntidiagonal

private def dst (n d : ℕ) :=
  (n.gcd d).divisors.sigma fun e => (n/e*(d/e)).divisorsAntidiagonal

private theorem split {m n : ℕ} (h : m ≠ 0) :
    ∃ e a b, 0 < e ∧ a.Coprime b ∧ m = e*a ∧ n = e*b := by
  have hp := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero h)
  exact ⟨_,_,_,hp,Nat.coprime_div_gcd_div_gcd hp,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm⟩

private theorem forward {n d x} (hx : x ∈ src n d) :
    (toUV x ∈ dst n d ∧ ofUV n d (toUV x) = x) ∧
    u x.1.1 * v x.1.2 * (u x.2.1 * v x.2.2) =
      u (toUV x).1 * v (toUV x).1 * (u (toUV x).2.1 * v (toUV x).2.2) := by
  rcases x with ⟨⟨i,j⟩,k,l⟩
  simp only [src, mem_product, Nat.mem_divisorsAntidiagonal] at hx
  rcases hx with ⟨⟨rfl,h1⟩,rfl,h2⟩
  obtain ⟨e,a,b,he,h,rfl,rfl⟩ := split (n := k) (right_ne_zero_of_mul h1)
  rw [to_trip _ _ _ _ _ he h]
  simp only [mul_ne_zero_iff, ← Nat.pos_iff_ne_zero] at h1 h2
  rcases h1 with ⟨hi, _, ha⟩
  rcases h2 with ⟨⟨_, hb⟩, hl⟩
  refine ⟨⟨?_, of_trip _ _ _ _ _ hi hb he h⟩, ?_⟩
  · rw [mul_left_comm i e, mul_assoc e b]
    simp only [dst, mem_sigma, Nat.mem_divisors, Nat.mem_divisorsAntidiagonal,
      Nat.mul_div_cancel_left _ he]
    exact ⟨⟨Nat.dvd_gcd (dvd_mul_right ..) (dvd_mul_right ..),
      (Nat.gcd_pos_of_pos_left _ (by positivity)).ne'⟩, by ring, by positivity⟩
  · simp only [map_mul]
    ring

private theorem backward {n d y} (hy : y ∈ dst n d) :
    ofUV n d y ∈ src n d ∧ toUV (ofUV n d y) = y := by
  rcases y with ⟨e,r,s⟩
  simp only [dst, mem_sigma, Nat.mem_divisors, Nat.mem_divisorsAntidiagonal] at hy
  rcases hy with ⟨⟨he,h0⟩,h,hp⟩
  have he0 := Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero h0)
  obtain ⟨A,rfl⟩ := he.trans (Nat.gcd_dvd_left ..)
  obtain ⟨B,rfl⟩ := he.trans (Nat.gcd_dvd_right ..)
  rw [Nat.mul_div_cancel_left _ he0, Nat.mul_div_cancel_left _ he0] at h hp
  obtain ⟨i,a,b,hi,hc,rfl,rfl⟩ := split (n := r) (left_ne_zero_of_mul hp)
  rw [mul_assoc, mul_assoc, mul_right_inj' hi.ne'] at h
  obtain ⟨l,rfl⟩ : b ∣ B := hc.symm.dvd_of_dvd_mul_left ⟨_, h.symm⟩
  simp only [mul_ne_zero_iff, ← Nat.pos_iff_ne_zero] at hp
  rcases hp with ⟨⟨_,ha⟩,hb,hl⟩
  rw [mul_left_comm a b, mul_right_inj' hb.ne'] at h
  rw [h, mul_left_comm e i, ← mul_assoc e b, of_trip _ _ _ _ _ hi hb he0 hc]
  refine ⟨?_, to_trip _ _ _ _ _ he0 hc⟩
  simp only [src, mem_product, Nat.mem_divisorsAntidiagonal]
  exact ⟨⟨trivial, by positivity⟩, trivial, by positivity⟩

/-- Factorizations counted on both sides correspond via extracting
the gcd of one pair of factors. More explicitly, they take the form
`((i,e*a),(e*b,l)) ↔ (e,(i*b,a*l))` with `a,b` coprime. -/
theorem mul (n d : ℕ) : coeff u v n * coeff u v d =
    ∑ e ∈ (n.gcd d).divisors, u e * v e * coeff u v (n/e*(d/e)) := by
  unfold coeff
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product', sum_sigma']
  exact sum_bij' (fun x _ => toUV x) (fun y _ => ofUV n d y)
    (fun _ hx => (forward u v hx).1.1)
    (fun _ hy => (backward hy).1)
    (fun _ hx => (forward u v hx).1.2)
    (fun _ hy => (backward hy).2)
    (fun _ hx => (forward u v hx).2)

theorem recurrence {q : ℕ} (hq : q.Prime) (n : ℕ) :
    coeff u v (q*n) = (u q + v q) * coeff u v n -
      (if q ∣ n then u q * v q * coeff u v (n/q) else 0) := by
  rw [← prime u v hq, mul]
  split_ifs with h
  · simp [Nat.gcd_eq_left h, hq.divisors, Ne.symm hq.ne_one, Nat.div_self hq.pos]
  · simp [(hq.coprime_iff_not_dvd.mpr h).gcd_eq_one]

/-- Extend arbitrary prime values completely multiplicatively. -/
theorem extend (w : Nat.Primes → ℂ) : ∃ u : ℕ →*₀ ℂ, ∀ q, u q.val = w q := by
  let f (p : ℕ) := if h : p.Prime then w ⟨p,h⟩ else 0
  refine ⟨{
    toFun := fun n => if n = 0 then 0 else n.factorization.prod (fun p k => f p ^ k)
    map_zero' := by simp
    map_one' := by simp
    map_mul' := ?_
  }, ?_⟩
  · intro n m
    by_cases hn : n = 0
    · simp [hn]
    by_cases hm : m = 0
    · simp [hm]
    rw [_root_.ite_eq_right (mul_ne_zero hn hm), _root_.ite_eq_right hn, _root_.ite_eq_right hm, Nat.factorization_mul hn hm]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
  · intro q
    simp [q.prop.ne_zero, f, q.prop]

def Small (u : ℕ →*₀ ℂ) : Prop := ∀ q : Nat.Primes, ‖u q‖ ≤ (q.val : ℝ) ^ (1/2 : ℝ)

theorem Small.bound {u} (h : Small u) (n : ℕ) : ‖u n‖ ≤ (n : ℝ) ^ (1/2 : ℝ) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp => exact h ⟨p,hp⟩
  | mul a b ha hb =>
    rw [map_mul, norm_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    gcongr

open Filter in
theorem tau_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (#n.divisors : ℝ) ≤ C * (n : ℝ)^t := by
  obtain ⟨N,hN⟩ : ∃ N, ∀ p : ℕ, N ≤ p → (2 : ℝ) ≤ (p : ℝ)^t :=
    eventually_atTop.mp <|
      ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop _)
  let c : ℝ := max 1 ((2 : ℝ)^t - 1)⁻¹
  have hc : 1 ≤ c := le_max_left ..
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hc2 : 1 ≤ c * ((2 : ℝ)^t - 1) := by
    have h2 : 0 < (2 : ℝ)^t - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht)
    rw [← div_le_iff₀ h2, one_div]
    exact le_max_right ..
  refine ⟨c^N, pow_pos hc0 _, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow ht.ne']
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ n.factorization p)^t := by
      refine Finset.prod_le_prod₀ (by intros; positivity) fun p hp => ?_
      rw [Nat.cast_add, Nat.cast_one, add_comm, ← Real.rpow_natCast_mul (by positivity),
        mul_comm _ t, Real.rpow_mul_natCast (by positivity)]
      split_ifs with h
      · set k := n.factorization p
        calc
          _ ≤ c + (k:ℝ)*(c*(2^t-1)) := by
            exact add_le_add hc (le_mul_of_one_le_right (by positivity) hc2)
          _ = c * (1 + k*(2^t-1)) := by ring
          _ ≤ c * (1 + (2^t-1))^k := by
            gcongr
            exact one_add_mul_le_pow (by linarith [show 0<(2:ℝ)^t by positivity]) k
          _ ≤ _ := by
            rw [add_sub_cancel]
            gcongr
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      · rw [one_mul]
        apply le_trans (b := (2 : ℝ) ^ n.factorization p)
        · rw [add_comm]
          exact_mod_cast Nat.lt_two_pow_self
        · gcongr; exact hN p (not_lt.mp h)
    _ ≤ _ := by
      have h := Nat.prod_factorization_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization] at h
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (by intros; positivity)]
      simp_rw [← Nat.cast_pow, ← Nat.cast_prod, h]
      rw [prod_ite, prod_const, prod_const, one_pow, mul_one]
      gcongr
      exact (card_le_card (t := range N)
        (fun _ hm => mem_range.mpr (mem_filter.mp hm).2)).trans (card_range _).le

theorem bound (hu : Small u) (hv : Small v) {t : ℝ} (ht : 1/2 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖coeff u v n‖ ≤ C * (n : ℝ)^t := by
  obtain ⟨C,hC,h⟩ := tau_bound (sub_pos.mpr ht)
  refine ⟨C,hC,fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn, zero, norm_zero]; positivity
  calc
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, ‖u x.1 * v x.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, (n : ℝ) ^ (1/2 : ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_mul, ← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul (hu.bound _) (hv.bound _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, card_map]
      apply (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans
      rw [mul_assoc, ← Real.rpow_add (by positivity), sub_add_cancel]

private lemma nat_cpow_mul (i j : ℕ) (m : ℂ) :
    ((i:ℂ)*(j:ℂ))^m = (i:ℂ)^m * (j:ℂ)^m := by
  simpa using Complex.mul_cpow_ofReal_nonneg (a:=i) (b:=j) (by positivity) (by positivity) m

def term (m : ℂ) : ℕ →*₀ ℂ where
  toFun n := u n / (n:ℂ)^m
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by rw [map_mul, Nat.cast_mul, nat_cpow_mul, div_mul_div_comm]

theorem summable (hu : Small u) {m : ℂ} (hm : 3/2 < m.re) :
    Summable (fun n => ‖term u m n‖) := by
  have h : (1/2 - m.re : ℝ) < -1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (Real.summable_nat_rpow.mpr h)
  by_cases hn : n = 0
  · rw [hn, map_zero, norm_zero]; positivity
  change ‖u n / _‖ ≤ _
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega), Real.rpow_sub (by positivity)]
  gcongr
  exact hu.bound n

/-- Dirichlet series and Euler product. -/
theorem matches_prod (hu : Small u) (hv : Small v) {m : ℂ} (hm : 3/2 < m.re) :
    ∃ z, HasSum (fun n => coeff u v n / (n:ℂ)^m) z ∧
      HasProd (fun q : Nat.Primes =>
        (1 - u q / (q.val:ℂ)^m)⁻¹ * (1 - v q / (q.val:ℂ)^m)⁻¹) z := by
  have su := summable _ hu hm
  have sv := summable _ hv hm
  refine ⟨(∑' n, term u m n) * (∑' n, term v m n), ?_, ?_⟩
  case refine_2 =>
    have h := (EulerProduct.eulerProduct_completely_multiplicative_hasProd su).mul
      (EulerProduct.eulerProduct_completely_multiplicative_hasProd sv)
    have e (x : ℕ →*₀ ℂ) (p : ℕ) : x p / (p:ℂ)^m = term x m p := rfl
    simp only [e]
    exact h
  let g : (Σ n : ℕ, n.divisorsAntidiagonal) → ℕ × ℕ := fun x => x.2
  have hg : Function.Injective g := by
    rintro ⟨n,x,hx⟩ ⟨m,y,hy⟩ (rfl : x = y)
    cases ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
    rfl
  have ho : ∀ x ∉ Set.range g, term u m x.1 * term v m x.2 = 0 := by
    rintro ⟨i,j⟩ h
    have : i*j = 0 := by
      by_contra hp
      exact h ⟨⟨i*j, (i,j), Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp⟩⟩, rfl⟩
    rcases mul_eq_zero.mp this with hi|hj
    · simp [hi]
    · simp [hj]
  apply HasSum.sigma ((hg.hasSum_iff ho).mpr
    (su.of_norm.hasSum.mul sv.of_norm.hasSum (su.mul_norm sv).of_norm))
  intro n
  change HasSum (fun x : n.divisorsAntidiagonal =>
    term u m x.val.1 * term v m x.val.2) (coeff u v n / (n:ℂ)^m)
  suffices coeff u v n / (n:ℂ)^m = ∑ x : n.divisorsAntidiagonal,
      term u m x.val.1 * term v m x.val.2 by rw [this]; exact hasSum_fintype _
  rw [coeff, div_eq_mul_inv, sum_mul, ← Finset.sum_attach, attach_eq_univ]
  apply sum_congr rfl
  intro x _
  rw [← div_eq_mul_inv]
  change (u x.val.1 * v x.val.2) / (n : ℂ)^m = (u x.val.1 / (x.val.1:ℂ)^m) *
    (v x.val.2 / (x.val.2:ℂ)^m)
  rw [div_mul_div_comm, ← nat_cpow_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp x.prop).1]

/-- Strong induction principle suitable for the Hecke recurrence. -/
@[elab_as_elim]
theorem induction {P : ℕ → Prop} (hz : P 0) (ho : P 1)
    (hs : ∀ (q : Nat.Primes) n, P n → P (n/q.val) → P (q.val*n)) (n : ℕ) :
    P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · exact h0 ▸ hz
    by_cases h1 : n = 1
    · exact h1 ▸ ho
    obtain ⟨q,hq,k,rfl⟩ := Nat.exists_prime_and_dvd h1
    have h : k < q*k := lt_mul_of_one_lt_left
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)) hq.one_lt
    exact hs ⟨q,hq⟩ k (ih k h) (ih _ ((Nat.div_le_self ..).trans_lt h))

/-- Admissible local parameters: integral sum and product, and of
size at most sqrt(q). -/
def Pair (q : Nat.Primes) (t d : ℤ) : Prop :=
  ∃ x y : ℂ, x + y = t ∧ x * y = d ∧
    ‖x‖ ≤ (q.val : ℝ)^(1/2 : ℝ) ∧ ‖y‖ ≤ (q.val : ℝ)^(1/2 : ℝ)

structure HasRoots (t d : Nat.Primes → ℤ) (u v : ℕ →*₀ ℂ) : Prop where
  small_left : Small u
  small_right : Small v
  add (q : Nat.Primes) : u q + v q = t q
  mul (q : Nat.Primes) : u q * v q = d q

variable {t d : Nat.Primes → ℤ} {u v}

theorem exists_roots (h : ∀ q, Pair q (t q) (d q)) : ∃ u v, HasRoots t d u v := by
  choose x y ha hm hx hy using h
  obtain ⟨u,hu⟩ := extend x
  obtain ⟨v,hv⟩ := extend y
  exact ⟨u,v,⟨fun q => by rw [hu]; exact hx q,
    fun q => by rw [hv]; exact hy q,
    fun q => by rw [hu,hv,ha],
    fun q => by rw [hu,hv,hm]⟩⟩

theorem HasRoots.integer (h : HasRoots t d u v) (n : ℕ) : ∃ z : ℤ, (z:ℂ) = coeff u v n := by
  induction n using induction with
  | hz => exact ⟨0, by simp⟩
  | ho => exact ⟨1, by simp⟩
  | hs q n hn hn' =>
    obtain ⟨z,hz⟩ := hn
    obtain ⟨w,hw⟩ := hn'
    refine ⟨t q * z - (if q.val ∣ n then d q * w else 0), ?_⟩
    rw [recurrence _ _ q.prop, h.add, h.mul]
    split_ifs <;> simp [hz,hw]

structure Law (t d : Nat.Primes → ℤ) (a : ℕ → ℤ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  recu (q : Nat.Primes) (n : ℕ) :
    a (q.val*n) = t q * a n - (if q.val ∣ n then d q * a (n/q.val) else 0)

variable {a : ℕ → ℤ}

theorem HasRoots.law_iff (h : HasRoots t d u v) :
    Law t d a ↔ ∀ n, (a n : ℂ) = coeff u v n := by
  constructor
  · intro ha n
    induction n using induction with
    | hz => simp [ha.zero]
    | ho => simp [ha.one]
    | hs q n hn hn' =>
      rw [ha.recu, recurrence _ _ q.prop, h.add, h.mul]
      split_ifs <;> simp [hn,hn']
  · intro ha
    refine ⟨?_,?_,fun q n => ?_⟩
    · exact_mod_cast (ha 0).trans (zero ..)
    · exact_mod_cast (ha 1).trans (one ..)
    · apply_fun ((↑) : ℤ → ℂ)
      · rw [ha, recurrence _ _ q.prop, h.add, h.mul]
        split_ifs <;> simp [ha]
      · exact Int.cast_injective

theorem exists_law (h : ∀ q, Pair q (t q) (d q)) : ∃ a, Law t d a := by
  obtain ⟨u,v,hr⟩ := exists_roots h
  choose a ha using hr.integer
  exact ⟨a, hr.law_iff.mpr ha⟩

theorem Law.bound (ha : Law t d a) (h : ∀ q, Pair q (t q) (d q))
    {s : ℝ} (hs : 1/2 < s) : ∃ C : ℝ, 0 < C ∧ ∀ n, |(a n : ℝ)| ≤ C * (n : ℝ)^s := by
  obtain ⟨u,v,hr⟩ := exists_roots h
  simpa only [← hr.law_iff.mp ha, Complex.norm_intCast, Real.norm_eq_abs] using
    Blend.bound _ _ hr.small_left hr.small_right hs

theorem Law.hecke_with (ha : Law t d a) (h : ∀ q, Pair q (t q) (d q))
    (n k : ℕ) (P : ℕ → ℤ)
    (p0 : P 0 = 0) (p1 : P 1 = 1) (pm : ∀ i j, P (i*j) = P i * P j)
    (hd : ∀ q : Nat.Primes, q.val ∣ n.gcd k → d q = P q) :
    a n * a k = ∑ e ∈ (n.gcd k).divisors, P e * a (n/e*(k/e)) := by
  obtain ⟨u,v,hr⟩ := exists_roots h
  have hu (e : ℕ) (he : e ∣ n.gcd k) : u e * v e = P e := by
    induction e using Nat.recOnMul with
    | zero => simp [p0]
    | one => simp [p1]
    | prime q hq => simpa only [hd ⟨q,hq⟩ he] using hr.mul ⟨q,hq⟩
    | mul i j hi hj =>
      rw [map_mul, map_mul, mul_mul_mul_comm, hi ((dvd_mul_right ..).trans he),
        hj ((dvd_mul_left ..).trans he), pm, Int.cast_mul]
  apply Int.cast_injective (α := ℂ)
  push_cast
  simp only [hr.law_iff.mp ha]
  rw [Blend.mul]
  exact sum_congr rfl (fun e he => by rw [hu e (Nat.dvd_of_mem_divisors he)])

theorem Law.hecke (ha : Law t d a) (h : ∀ q, Pair q (t q) (d q))
    {k : ℕ} (hk : ∀ q : Nat.Primes, q.val ∣ k → d q = q.val) (n : ℕ) :
    a n * a k = ∑ e ∈ (n.gcd k).divisors, e * a (n/e*(k/e)) :=
  ha.hecke_with h n k Nat.cast (by simp) (by simp) (by simp)
    (fun q he => hk q (he.trans (Nat.gcd_dvd_right ..)))

theorem Law.coprime (ha : Law t d a) (h : ∀ q, Pair q (t q) (d q))
    {n k : ℕ} (hk : n.Coprime k) : a (n*k) = a n * a k := by
  rw [ha.hecke_with h n k Nat.cast (by simp) (by simp) (by simp) (by
    intro q hq
    rw [hk.gcd_eq_one] at hq
    exact (q.prop.not_dvd_one hq).elim)]
  simp [hk.gcd_eq_one]

theorem Law.hecke_mask (ha : Law t d a) (h : ∀ q, Pair q (t q) (d q)) (n k D : ℕ)
    (hd : ∀ q : Nat.Primes, d q = if q.val ∣ D then 0 else q.val) :
    a n * a k = ∑ e ∈ (n.gcd k).divisors,
      if e.Coprime D then (e:ℤ) * a (n/e*(k/e)) else 0 := by
  rw [ha.hecke_with h n k (fun e => if e.Coprime D then (e:ℤ) else 0) (by simp) (by simp)]
  · simp [ite_mul]
  · intro i j; simp only [Nat.coprime_mul_iff_left]; split_ifs <;> simp_all
  · intro q _; simp [hd, q.prop.coprime_iff_not_dvd]

theorem Law.euler (ha : Law t d a) (h : ∀ q, Pair q (t q) (d q))
    {m : ℂ} (hm : 3/2 < m.re) :
    ∃ z : ℂ, HasSum (fun n => a n / (n:ℂ)^m) z ∧
      HasProd (fun q => (1 - t q / (q.val:ℂ)^m + d q / ((q.val:ℂ)^m)^2)⁻¹) z := by
  obtain ⟨u,v,hr⟩ := exists_roots h
  obtain ⟨z,hz,hprod⟩ := matches_prod _ _ hr.small_left hr.small_right hm
  refine ⟨z, ?_, ?_⟩
  · simp_rw [hr.law_iff.mp ha]
    exact hz
  · have eq (q : Nat.Primes) :
        (1 - t q / (q.val:ℂ)^m + d q / ((q.val:ℂ)^m)^2)⁻¹ =
          (1 - u q / (q.val:ℂ)^m)⁻¹ * (1 - v q / (q.val:ℂ)^m)⁻¹ := by
      rw [← hr.add, ← hr.mul, ← mul_inv]
      congr 1
      ring
    simp_rw [eq]
    exact hprod

theorem Law.prime (ha : Law t d a) (q : Nat.Primes) : a q = t q := by
  simpa [ha.one, q.prop.not_dvd_one] using ha.recu q 1

theorem Law.unique (ha : Law t d a) {b} (hb : Law t d b) : a = b := by
  funext n
  induction n using induction with
  | hz => rw [ha.zero,hb.zero]
  | ho => rw [ha.one,hb.one]
  | hs q n hn hn' => rw [ha.recu,hb.recu,hn,hn']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blend
