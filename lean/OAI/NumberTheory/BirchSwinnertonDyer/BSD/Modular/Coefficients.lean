module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blend.Blend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Elliptic series and deleted Euler products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common

variable {E : EC ℚ} {q : Nat.Primes} {t : ℤ}

namespace MatchFactor

open Polynomial

theorem inj {t' : ℤ} (h : MatchFactor E q t) (h' : MatchFactor E q t') : t = t' := by
  have e := h.symm.trans h'
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rwa [add_left_inj, sub_right_inj, mul_left_inj' X_ne_zero, C_inj, div_left_inj' hq,
    Int.cast_inj] at e

private theorem wt (z : ℂ) (hz : (E.euler (ratPlace q)).eval z = 0) :
    ‖z‖ ≤ (q.val : ℝ)^(-1/2 : ℝ) := by
  have hg := E.eulerCompatible.good
  exact hg.root_le (ratPlace q) z ((mem_roots (hg.monic _).ne_zero).mpr hz)

theorem not_eq (h : MatchFactor E q t) : t ≠ q.val + 1 := by
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  intro e
  have := wt (E:=E) (q:=q) 1 (by rw [h,e]; simp; field_simp; ring)
  rw [norm_one] at this
  exact this.not_gt (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast q.prop.one_lt) (by norm_num))

private theorem wt' (h : MatchFactor E q t) (x y : ℂ) (ha : x + y = t)
    (hm : x*y = q.val) : ‖x‖ ≤ (q.val : ℝ)^(1/2 : ℝ) := by
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have hr : (0 : ℝ) < q.val := by exact_mod_cast q.prop.pos
  have hw := wt (E:=E) (q:=q) (x / q.val) (by
    rw [h, ← ha]
    simp
    field_simp
    linear_combination -hm)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hr, ← Real.rpow_add_one hr.ne'] at hw
  simpa only [show (-1:ℝ)/2+1=1/2 by norm_num] using hw

theorem pair (h : MatchFactor E q t) : Blend.Pair q t q.val := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((t/2 : ℂ)^2 - q.val) (n:=2) (by decide)
  set x := t/2 + z
  set y := t/2 - z
  have ha : x + y = t := by unfold x y; ring
  have hm : x*y = q.val := by unfold x y; linear_combination -hz
  exact ⟨x,y,ha,by simpa using hm, wt' h _ _ ha hm,
    wt' h y x (by rwa [add_comm]) (by rwa [mul_comm])⟩

theorem degree (h : MatchFactor E q t) : (E.euler (ratPlace q)).natDegree = 2 := by
  rw [h]
  compute_degree!

end MatchFactor

private theorem deq (E : EC ℚ) (q : Nat.Primes) (m : ℕ) :
    E.euler.D (ratPlace q) (m-1) =
      (E.euler (ratPlace q)).eval ((q.val:ℂ)^m/q.val) /
        ((q.val:ℂ)^m/q.val)^(E.euler (ratPlace q)).natDegree := by
  have hq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have hn := div_ne_zero (pow_ne_zero m hq) hq
  let := invertibleOfNonzero hn
  rw [Euler.D, show Euler.q (ratPlace q) = q.val from rfl, Complex.cpow_neg,
    Complex.cpow_sub _ _ hq, Complex.cpow_one, Complex.cpow_natCast,
    eq_div_iff (pow_ne_zero _ hn)]
  have := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ)
    ((q.val:ℂ)^m/q.val) (E.euler (ratPlace q))
  rw [invOf_eq_inv] at this
  exact this

private theorem MatchFactor.localD (h : MatchFactor E q t) (m : ℕ) :
    E.euler.D (ratPlace q) (m-1) =
      1 - t / (q.val:ℂ)^m + q.val / ((q.val:ℂ)^m)^2 := by
  have hq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [deq, h.degree, h]
  simp
  field_simp

private theorem d_rat (E : EC ℚ) (m : ℕ) (v : FPlace ℚ) :
    ∃ c : ℚ, (c:ℂ) = E.euler.D v (m-1) := by
  obtain ⟨q,rfl⟩ : ∃ q, ratPlace q = v := ⟨v,rfl⟩
  rw [deq]
  obtain ⟨P,hP⟩ := E.eulerCompatible.rational (ratPlace q)
  generalize (E.euler (ratPlace q)).natDegree = d
  exact ⟨P.eval ((q.val:ℚ)^m/q.val) / ((q.val:ℚ)^m/q.val)^d, by
    rw [hP]
    rw [Rat.cast_div]
    congr 1
    · simpa using (Polynomial.eval_map_apply (p:=P) (algebraMap ℚ ℂ) ((q.val:ℚ)^m/q.val)).symm
    · push_cast; rfl⟩

theorem DS_rat (E : EC ℚ) {m : ℕ} (hm : 2 ≤ m) (S : Finset (FPlace ℚ)) :
    ∃ c : ℚ, c ≠ 0 ∧ (c:ℂ) = E.euler.DS S (m-1) := by
  choose c hc using d_rat E m
  have he : ((∏ v ∈ S, c v : ℚ) : ℂ) = E.euler.DS S (m-1) := by
    rw [Rat.cast_prod]
    exact Finset.prod_congr rfl fun v _ => hc v
  have hg := E.eulerCompatible.good
  have h : (-1:ℝ)/2 < (m - 1:ℂ).re := by
    simp; linarith [(show (2:ℝ) ≤ m by exact_mod_cast hm)]
  refine ⟨_,?_,he⟩
  rw [← Rat.cast_ne_zero (α:=ℂ), he]
  exact hg.DS_ne_zero h S

namespace Blend

theorem pair_zero (q : Nat.Primes) : Pair q 0 0 :=
  ⟨0,0,by simp,by simp,by rw [norm_zero]; positivity,by rw [norm_zero]; positivity⟩

/-- Twist by a completely multiplicative function. -/
theorem Law.twist {t d} {a} (h : Law t d a) (χ : ℕ →* ℤ) :
    Law (fun q => χ q * t q) (fun q => χ q ^ 2 * d q) (fun n => χ n * a n) where
  zero := by simp [h.zero]
  one := by simp [h.one]
  recu q n := by
    rw [map_mul, h.recu]
    split_ifs with hd
    · obtain ⟨m,rfl⟩ := hd
      rw [map_mul, Nat.mul_div_cancel_left _ q.prop.pos]
      ring
    · ring

end Blend

namespace Series

def det (S : Finset Nat.Primes) (q : Nat.Primes) : ℤ :=
  if q ∈ S then 0 else q.val

variable {S : Finset Nat.Primes} {a : ℕ → ℤ}

theorem deleted (h : Series E S a) (hq : q ∈ S) : a q = 0 := by simpa using h.delete q hq 1

theorem law (h : Series E S a) : Blend.Law (fun q => a q) (det S) a where
  zero := h.zero
  one := h.one
  recu q n := by
    by_cases hq : q ∈ S
    · simp [h.deleted hq, det, hq, h.delete]
    · simpa [det,hq] using h.hecke q hq n

theorem of_law {t} (ha : Blend.Law t (det S) a)
    (hz : ∀ q ∈ S, t q = 0) (hm : ∀ q ∉ S, MatchFactor E q (t q)) :
    Series E S a where
  zero := ha.zero
  one := ha.one
  delete q hq n := by simp [ha.recu q n,det,hq,hz]
  hecke q hq n := by simpa [det,hq,ha.prime q] using ha.recu q n
  factor q hq := by rw [ha.prime]; exact hm _ hq

theorem exists_of_match (h : ∀ q ∉ S, ∃ t, MatchFactor E q t) :
    ∃ a, Series E S a := by
  let t (q : Nat.Primes) := if hq : q ∈ S then 0 else (h q hq).choose
  have h0 (q) (hq : q ∈ S) : t q = 0 := by simp [t,hq]
  have hm (q) (hq : q ∉ S) : MatchFactor E q (t q) := by
    simpa [t,hq] using (h q hq).choose_spec
  have hp (q) : Blend.Pair q (t q) (det S q) := by
    by_cases hq : q ∈ S
    · simpa [h0,det,hq] using Blend.pair_zero q
    · simpa [det,hq] using (hm _ hq).pair
  obtain ⟨a,ha⟩ := Blend.exists_law hp
  exact ⟨a, of_law ha h0 hm⟩

theorem pair (h : Series E S a) (q) : Blend.Pair q (a q) (det S q) := by
  by_cases hq : q ∈ S
  · simpa [det,hq,h.deleted hq] using Blend.pair_zero q
  · simpa [det,hq] using (h.factor _ hq).pair

theorem unique' (h : Series E S a) {b} (hb : Series E S b) : a = b := by
  apply h.law.unique
  have eq : (fun q : Nat.Primes => a q.val) = (fun q => b q.val) := by
    funext q
    by_cases hq : q ∈ S
    · rw [h.deleted hq,hb.deleted hq]
    · exact (h.factor _ hq).inj (hb.factor _ hq)
  rw [eq]
  exact hb.law

theorem hecke_sum' (h : Series E S a) {d : ℕ} (_hd : 0 < d)
    (hS : ∀ q ∈ S, ¬q.val ∣ d) (n : ℕ) :
    a n * a d = ∑ e ∈ (n.gcd d).divisors, (e : ℤ) * a (n/e * (d/e)) :=
  h.law.hecke h.pair (fun q hq => _root_.ite_eq_right (fun hm => hS q hm hq)) n

theorem bound' (h : Series E S a) {t : ℝ} (ht : 1/2 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(a n : ℝ)| ≤ C * (n : ℝ)^t :=
  h.law.bound h.pair ht

theorem hasSum_complex (h : Series E S a) {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun n : ℕ => a n / (n:ℂ)^m) (E.euler.DS S (m-1) * E.L m) := by
  have hs : 3/2 < (m:ℂ).re := by
    simp; linarith [(show (2:ℝ) ≤ m by exact_mod_cast hm)]
  have hh := h.law.euler h.pair hs
  simp only [Complex.cpow_natCast] at hh
  obtain ⟨z, hz, hp⟩ := hh
  have hg := E.eulerCompatible.good
  have hm' : (-1:ℝ)/2 + 1 < (m-1:ℂ).re := by
    simp; linarith [(show (2:ℝ) ≤ m by exact_mod_cast hm)]
  rw [AV.L, ← hg.L_without hm']
  suffices z = (E.euler.without S).L (m-1) by rw [← this]; exact hz
  apply hp.unique
  have eq :
      (fun q : Nat.Primes => (1 - a q / (q.val:ℂ)^m +
        det S q / ((q.val:ℂ)^m)^2)⁻¹) =
      (fun q => ((E.euler.without S).D (ratPlace q) (m-1))⁻¹) := by
    funext q
    classical
    rw [Euler.D_without]
    split_ifs with hq
    · have hq : q ∈ S := hq
      simp [h.deleted hq,det,hq]
    · have hq : q ∉ S := hq
      simp [det,hq,(h.factor q hq).localD]
  rw [eq]
  exact (hg.without _).hasProd_L hm'

/-- Coprimality mask as a completely multiplicative function. -/
def mask (D : ℕ) : ℕ →* ℤ where
  toFun n := if n.Coprime D then 1 else 0
  map_one' := by simp
  map_mul' m n := by simp only [Nat.coprime_mul_iff_left]; split_ifs <;> simp_all

theorem mask_periodic (D : ℕ) : Function.Periodic (mask D) D := by
  intro n
  simp [mask]

theorem mask_prime (D : ℕ) (q : Nat.Primes) :
    mask D q = if q.val ∣ D then 0 else 1 := by
  simp [mask,q.prop.coprime_iff_not_dvd]

theorem deplete (h : Series E S a) {D : ℕ} {T : Finset Nat.Primes}
    (hT : ∀ q : Nat.Primes, q ∈ T ↔ q ∈ S ∨ q.val ∣ D) :
    Series E T (fun n => mask D n * a n) := by
  apply of_law (t := fun q : Nat.Primes => mask D q * a q)
  · have he : det T = fun q : Nat.Primes => mask D q ^ 2 * det S q := by
      funext q
      by_cases hd : q.val ∣ D <;> simp [det,hT,mask_prime,hd]
    rw [he]
    exact h.law.twist _
  · intro q hq
    rcases (hT q).mp hq with hm|hd
    · simp [h.deleted hm]
    · simp [mask_prime,hd]
  · intro q hq
    rw [hT, not_or] at hq
    simpa [mask_prime,hq.2] using h.factor q hq.1

def den (T : Finset Nat.Primes) : ℕ := ∏ q ∈ T, q.val

theorem den_pos (T : Finset Nat.Primes) : 0 < den T :=
  Finset.prod_pos fun q _ => q.prop.pos

theorem dvd_den (T : Finset Nat.Primes) (q : Nat.Primes) : q.val ∣ den T ↔ q ∈ T := by
  rw [den, (Nat.prime_iff.mp q.prop).dvd_finsetProd_iff]
  refine ⟨?_, fun h => ⟨q,h,dvd_rfl⟩⟩
  rintro ⟨r, hr, hd⟩
  have he : q = r := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop r.prop).mp hd)
  rwa [he]

theorem enlarge (h : Series E S a) {T : Finset Nat.Primes} (hT : S ⊆ T) :
    Series E T (fun n => mask (den T) n * a n) :=
  h.deplete (fun q => by rw [dvd_den]; exact ⟨Or.inr,fun e => e.elim (fun h => hT h) id⟩)

theorem hasSum' (h : Series E S a) {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D) :
    ∃ (z : ℝ) (c : ℚ), c ≠ 0 ∧ (z : ℂ) = E.L m ∧
      HasSum (fun n : ℕ => if n.Coprime D then a n / (n : ℝ)^m else 0) (c * z) := by
  let T : Finset Nat.Primes := S ∪ D.primeFactors.subtype Nat.Prime
  have ht (q) : q ∈ T ↔ q ∈ S ∨ q.val ∣ D := by
    simp only [T, Finset.mem_union]
    refine or_congr Iff.rfl ((show q ∈ _ ↔ q.val ∈ D.primeFactors from
      Finset.mem_subtype).trans ?_)
    simp [Nat.mem_primeFactors,q.prop,hD.ne']
  obtain ⟨c,hc,hce⟩ := DS_rat E hm T
  let f (n : ℕ) : ℝ := if n.Coprime D then a n / (n : ℝ)^m else 0
  have hf : HasSum (fun n => (f n : ℂ)) (c * E.L m) := by
    rw [hce]
    convert (h.deplete ht).hasSum_complex hm using 1
    funext n
    change (↑(if n.Coprime D then a n / (n:ℝ)^m else 0) : ℂ) =
      ((if n.Coprime D then (1:ℤ) else 0) * a n : ℤ) / (n:ℂ)^m
    split_ifs <;> simp
  have hsum : Summable f := by
    simpa using hf.summable
  let s := ∑' n, f n
  have hs : (s:ℂ) = c * E.L m := (Complex.hasSum_ofReal.mpr hsum.hasSum).unique hf
  refine ⟨s / c, c, hc, ?_, ?_⟩
  · rw [Complex.ofReal_div, Complex.ofReal_ratCast, hs, mul_div_cancel_left₀ _ (by exact_mod_cast hc)]
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hc)]
    exact hsum.hasSum

end Series
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
