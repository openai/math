module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Meridian

/-!
# Finite Euler factors and deletion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open scoped Classical ComplexConjugate

/-- Primes dividing d. -/
def support (d : ℕ+) : Finset Nat.Primes :=
  d.val.primeFactors.subtype _

lemma mem_support {d : ℕ+} {p : Nat.Primes} :
    p ∈ support d ↔ pp p ∣ d := by
  refine (Finset.mem_subtype.trans Nat.mem_primeFactors).trans ?_
  rw [PNat.dvd_iff]
  exact ⟨fun h => h.2.1,fun h => ⟨p.prop,h,d.pos.ne'⟩⟩

lemma support_cp {d : ℕ+} {p : Nat.Primes} :
    (pp p).Coprime d ↔ p ∉ support d := by
  rw [mem_support,pp_cp,PNat.dvd_iff]; rfl

lemma support_mul (d e : ℕ+) : support (d*e) = support d ∪ support e := by
  ext p
  rw [Finset.mem_union, ← not_iff_not, not_or, ← support_cp,
    ← support_cp, ← support_cp, cp_mul₂]

lemma disjoint_support {d e : ℕ+} (hcp : d.Coprime e) :
    Disjoint (support d) (support e) :=
  Finset.disjoint_left.mpr fun _ h => support_cp.mp (hcp.coprime_dvd_left (mem_support.mp h))

@[simp] lemma support_one : support 1 = ∅ := by
  ext p
  rw [mem_support,PNat.dvd_iff]
  simp [pp,p.prop.ne_one]

lemma support_prime (p : Nat.Primes) (k : ℕ) (hk : 0 < k) :
    support (pp p ^ k) = {p} := by
  ext q
  rw [mem_support,PNat.dvd_iff,Finset.mem_singleton]
  constructor
  · intro h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (q.prop.dvd_of_dvd_pow h))
  · rintro rfl
    exact dvd_pow_self _ hk.ne'

namespace Globe

variable (G : Globe) (p : Nat.Primes)

def localX (p : Nat.Primes) (z : ℂ) :=
  cexp ((-1/2-z)*ht (pp p))

def poly (z : ℂ) :=
  1 - G.a (pp p) * localX p z + G.det p * (localX p z)^2

def cut (d : ℕ+) (z : ℂ) :=
  ∏ p ∈ support d, G.poly p z


lemma cut_mul {d e : ℕ+} (hcp : d.Coprime e) (z : ℂ) :
    G.cut (d*e) z = G.cut d z * G.cut e z := by
  rw [cut, support_mul, Finset.prod_union (disjoint_support hcp)]
  rfl

@[simp] lemma cut_one (z : ℂ) : G.cut 1 z = 1 := by simp [cut]

@[fun_prop] lemma diff_poly : Differentiable ℂ (G.poly p) := by
  unfold poly localX; fun_prop

@[fun_prop] lemma diff_cut (d : ℕ+) : Differentiable ℂ (G.cut d) := by
  unfold cut; fun_prop

lemma poly_pair (P : G.Pair p) (z : ℂ) :
    G.poly p z = (1 - P.α * localX p z) * (1 - P.β * localX p z) := by
  rw [poly,P.trace,P.det]; ring

lemma x_tab (z : ℂ) :
    Tab (localX p z) ((-1/2-z.re) * ht (pp p)) := by
  refine (tab_exp _).mono ?_
  simp

lemma poly_small {z : ℂ} (hz : 0 ≤ z.re) : ‖G.poly p z‖ ≤ 4 := by
  have h {a : ℂ} (ha : Tab a (1/2*ht (pp p))) : ‖1 - a * localX p z‖ ≤ 2 := by
    have q := ((ha.mul (x_tab p z)).mono (b := 0)
      (by linarith [mul_nonneg hz (ht_nonneg (pp p))])).le
    rw [Real.exp_zero] at q
    exact (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  let P := G.pair p
  rw [G.poly_pair p P,norm_mul]
  exact (mul_le_mul (h (P.tab_α G.crude)) (h (P.tab_β G.crude))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)


lemma cut_tab {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ (G : Globe) d (z : ℂ), 0 ≤ z.re → Tab (G.cut d z) (C + ε * ht d) := by
  obtain ⟨C,h⟩ := tau_exp (half_pos he)
  refine ⟨2*C,fun G d z hz => ?_⟩
  have bound : ‖G.cut d z‖ ≤ (dd d)^2 := by
    induction d using on_prime_parts with
    | one => simp [dd_one]
    | prime p k hk =>
      rw [cut,support_prime _ _ hk,Finset.prod_singleton,dd_prime]
      exact (G.poly_small p hz).trans (by
        have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
        nlinarith)
    | mult a b hc u v =>
      rw [G.cut_mul hc,norm_mul,dd_mult hc,mul_pow]
      exact mul_le_mul u v (norm_nonneg _) (sq_nonneg _)
  exact bound.trans ((pow_le_pow_left₀ (dd_nonneg d) (h d) 2).trans
    (by rw [sq,← Real.exp_add]; exact le_of_eq (by ring_nf)))


/-! ## Euler identity -/

lemma term_one (z : ℂ) : G.term z 1 = 1 := by simp [term,G.one]

lemma term_mult (z : ℂ) {m n : ℕ+} (hc : m.Coprime n) :
    G.term z (m*n) = G.term z m * G.term z n := by
  rw [term,G.mult hc, ht_mul, Complex.ofReal_add,mul_add,Complex.exp_add,term,term]
  ring

lemma term_prime (z : ℂ) (k : ℕ) :
    G.term z (pp p ^ k) = G.a (pp p ^ k) * (localX p z)^k := by
  rw [term,localX, ← Complex.exp_nat_mul,ht_pow]
  push_cast; ring_nf

variable {z : ℂ}

lemma poly_series (hz : 1 < z.re) :
    G.poly p z * ∑' k : ℕ, G.term z (pp p ^ k) = 1 := by
  have h : Summable (fun k : ℕ => G.term z (pp p ^ k)) :=
    (G.std_sum hz).summable.comp_injective (pp_pow_inj p)
  have eq := ((hasSum_nat_add_iff' 2).mpr h.hasSum).unique
    (((((hasSum_nat_add_iff' 1).mpr h.hasSum).mul_left (G.a (pp p)*localX p z)).sub
      (h.hasSum.mul_left (G.det p * (localX p z)^2))).congr_fun fun k => by
        simp only [term_prime,G.hecke]
        ring)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,
    term_one,pow_one] at eq
  unfold poly
  rw [show G.term z (pp p) = G.a (pp p) * localX p z from rfl] at eq
  linear_combination eq


lemma cut_euler (d : ℕ+) (hz : 1 < z.re) :
    HasProd (fun p => if (pp p).Coprime d then (G.poly p z)⁻¹ else 1)
      (G.cut d z * G.std z) := by
  have e := primeSeries (G.term_one z) (G.term_mult z) (G.std_sum hz)
  have l := hasProd_subtype_iff_mulIndicator.mp
    ((support d).hasProd (fun p => G.poly p z))
  refine (l.mul e).congr_fun fun p => ?_
  rw [support_cp, Set.mulIndicator_apply]
  by_cases h : p ∈ support d
  · simp [h,G.poly_series p hz]
  · simpa [h] using inv_eq_of_mul_eq_one_right (G.poly_series p hz)

lemma cut_sum (d : ℕ+) (hz : 1 < z.re) :
    HasSum (fun n : Hard d => G.term z n.1) (G.cut d z * G.std z) := by
  have h := (G.std_sum hz).summable
  have eq := (G.cut_euler d hz).unique
    ((maskSeries d h (G.term_one z) (G.term_mult z)).congr_fun fun p => by
      rw [inv_eq_of_mul_eq_one_right (G.poly_series p hz)])
  rw [eq]
  exact mask_hard.mp (mask_sum d h).hasSum

end Globe


namespace Setup

variable (s : Setup) (p : Nat.Primes) {z : ℂ}

def front (z : ℂ) : ℂ := (s.globe.cut s.M0 z)⁻¹

lemma poly_away {u : ℝ} (hu : -1/2 < u) :
    ∃ r > 0, ∀ z : ℂ, u ≤ z.re → r ≤ ‖s.globe.poly p z‖ := by
  let d := 1 - rexp ((-1/2-u) * ht (pp p))
  have pos : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (pp_growth p)))
  refine ⟨d*d,mul_pos pos pos, fun z hz => ?_⟩
  let P := s.globe.pair p
  rw [s.globe.poly_pair p P,norm_mul]
  have h {a : ℂ} (ha : Tab a (0 * ht (pp p))) :
      d ≤ ‖1 - a * Globe.localX p z‖ := by
    refine le_trans ?_ (norm_sub_norm_le ..)
    rw [norm_one]
    exact sub_le_sub_left ((ha.mul (Globe.x_tab p z)).mono
      (by linarith [mul_le_mul_of_nonneg_right hz (pp_growth p).le])) 1
  exact mul_le_mul (h (P.tab_α s.globe_type)) (h (P.tab_β s.globe_type)) pos.le (norm_nonneg _)

lemma cut_away {u : ℝ} (hu : -1/2 < u) :
    ∃ r > 0, ∀ z : ℂ, u ≤ z.re → r ≤ ‖s.globe.cut s.M0 z‖ := by
  choose r pos h using fun p => s.poly_away p hu
  refine ⟨_, Finset.prod_pos (s := support s.M0) (fun p _ => pos p), fun z hz => ?_⟩
  rw [Globe.cut,norm_prod]
  exact Finset.prod_le_prod₀ (fun p _ => (pos p).le) (fun p _ => h p z hz)

lemma cut_ne (hz : -1/2 < z.re) : s.globe.cut s.M0 z ≠ 0 :=
  let ⟨_,pos,h⟩ := s.cut_away hz
  norm_pos_iff.mp (pos.trans_le (h z le_rfl))

lemma front_diff (hz : -1/2 < z.re) : DifferentiableAt ℂ s.front z :=
  (s.globe.diff_cut _ z).inv (s.cut_ne hz)

lemma front_tab {u : ℝ} (hu : -1/2 < u) :
    ∃ C, ∀ z : ℂ, u ≤ z.re → Tab (s.front z) C := by
  obtain ⟨d,pos,h⟩ := s.cut_away hu
  exact ⟨d⁻¹, fun z hz => by
    rw [front,Tab,norm_inv]
    exact (inv_anti₀ pos (h z hz)).trans (le_fee _)⟩

open scoped ComplexOrder in
lemma poly_pos : 0 < s.globe.poly p 0 := by
  let a := (s.L (pp p)).re
  let x := rexp (-1/2 * ht (pp p))
  have xp : 0 < x := Real.exp_pos _
  have xl : x < 1 := Real.exp_lt_one_iff.mpr (by linarith [pp_growth p])
  have xc : Globe.localX p 0 = x := by
    unfold Globe.localX x; push_cast; rw [sub_zero]
  have ac : s.globe.a (pp p) = a :=
    Complex.ext rfl (s.real _)
  let P := s.globe.pair p
  have ar : a = P.α.re + P.β.re := congrArg Complex.re P.trace
  have ha : P.α.re ≤ 1 :=
    (Complex.re_le_norm _).trans (by simpa using (P.tab_α s.globe_type).le)
  have hb : P.β.re ≤ 1 :=
    (Complex.re_le_norm _).trans (by simpa using (P.tab_β s.globe_type).le)
  rw [Globe.poly,ac,xc]
  rcases (show s.globe.det p = 1 ∨ s.globe.det p = 0 by
    rw [globe_det,bright]; split <;> simp) with g|b
  · rw [g,one_mul]
    exact_mod_cast (show 0 < 1 - a*x + x^2 by
      nlinarith [show a ≤ 2 by linarith, sq_pos_of_pos (sub_pos.mpr xl)])
  · rw [b,zero_mul,add_zero]
    rw [P.det,mul_eq_zero] at b
    have w : a ≤ 1 := by
      rcases b with h|h <;> simp only [ar,h,Complex.zero_re] <;> linarith
    exact_mod_cast (show 0 < 1 - a*x by nlinarith)

open scoped ComplexOrder in
lemma front_pos : 0 < s.front 0 :=
  inv_pos.mpr (Finset.prod_pos fun p _ => s.poly_pos p)


variable {s t : Setup} {q : ℕ+}

lemma Spins.agree (h : s.Spins q t) (hq : s.Good q) :
    t.globe.cut s.M0 z = s.globe.cut s.M0 z := by
  unfold Globe.cut
  refine Finset.prod_congr rfl fun p hp => ?_
  have soft := soft_dvd (mem_support.mp hp)
  have cp := soft.cp (hq.cp s.pm)
  rw [Globe.poly,Globe.poly,globe_a,globe_a,globe_det,globe_det,
    h.coeff, hq.chi_eq s.pm s.eight soft, mul_one]
  simp [bright,h.level,cp_mul₂,cp_sq₂,cp]

lemma Spins.restore (h : s.Spins q t) (hq : s.Good q) (hz : -1/2 < z.re) :
    s.front z * t.globe.cut s.M0 z = 1 := by
  rw [h.agree hq,front,inv_mul_cancel₀ (s.cut_ne hz)]

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
