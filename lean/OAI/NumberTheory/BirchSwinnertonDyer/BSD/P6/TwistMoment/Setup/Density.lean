module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Bounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

/-! ## Dirichlet terms

`step`: standard power; `even` and `sqCoeff`: coefficients for
even-index (here index refers to prime-power exponent) and square series.
-/

def step (z : ℂ) (n : ℕ+) : ℂ := cexp (-z * ht n)

lemma step_one (z : ℂ) : step z 1 = 1 := by simp [step, ht_one]

lemma step_mul (z : ℂ) (m n : ℕ+) :
    step z (m*n) = step z m * step z n := by
  rw [step, ht_mul, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

lemma step_pow (z : ℂ) (n : ℕ+) (k : ℕ) :
    step z (n^k) = step z n ^ k := by
  induction k with
  | zero => simp [step_one]
  | succ k h => rw [pow_succ, step_mul, h, pow_succ]

lemma step_two (z : ℂ) (n : ℕ+) : step (2*z) n = step z n ^ 2 := by
  simp only [step, sq, ← Complex.exp_add]; congr 1; ring

lemma step_tab (z : ℂ) (n : ℕ+) : Tab (step z n) (-z.re * ht n) :=
  (tab_exp _).mono (by simp)

lemma step_sum {z : ℂ} (hz : 1 < z.re) :
    HasSum (step z) (riemannZeta z) := by
  have h := ((pays_ht (-z.re) (by linarith)).summable (step_tab z)).hasSum
  suffices riemannZeta z = ∑' n, step z n by rwa [this]
  unfold step ht
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz, tsum_pnat_eq_tsum_succ (f := fun n =>
    cexp (-z * Real.log n))]
  refine tsum_congr fun n => ?_
  rw [one_div, Complex.cpow_def_of_ne_zero, ← Complex.exp_neg]
  · simp [Complex.ofReal_log (by positivity : (0:ℝ) ≤ ↑n + 1), mul_comm]
  · exact_mod_cast n.succ_ne_zero

def even (z : ℂ) (n : ℕ+) : ℂ := s.L (n^2) * step z n
def sqCoeff (z : ℂ) (n : ℕ+) : ℂ := s.L n ^ 2 * step z n

lemma even_bound {t : ℝ} (ht' : 1 < t) :
    ∃ c, Pays c ∧ ∀ z : ℂ, t ≤ z.re → ∀ n, Tab (s.even z n) (c n) := by
  obtain ⟨C,hC⟩ := s.growth ((t-1)/4) (by linarith)
  refine ⟨_, (pays_ht (-(t+1)/2) (by linarith)).const_add C, fun z hz n => ?_⟩
  exact ((hC _).mul (step_tab ..)).mono (by
    rw [ht_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hz (ht_nonneg n)])

lemma even_summable {z : ℂ} (hz : 1 < z.re) :
    Summable (s.even z) :=
  let ⟨_, h, he⟩ := s.even_bound hz
  h.summable (he _ le_rfl)

lemma sq_summable {z : ℂ} (hz : 1 < z.re) :
    Summable (s.sqCoeff z) := by
  obtain ⟨C,hC⟩ := s.growth ((z.re-1)/4) (by linarith)
  refine ((pays_ht (-(z.re+1)/2) (by linarith)).const_add (2*C)).summable fun n => ?_
  rw [sqCoeff, sq]
  exact (((hC _).mul (hC _)).mul (step_tab ..)).mono (by linarith)

/-! ## Sieve density -/

def bite (n : ℕ+) : ℂ := mob n * step 2 n

def density (a : ℕ+) : ℂ := ∑' n, mask a bite n

lemma bite_summable : Summable bite :=
  (pays_ht (-2) (by norm_num)).summable fun n =>
    ((tab_mob n).mul (step_tab ..)).mono (by simp)

lemma density_sum (a : ℕ+) : HasSum (mask a bite) (density a) :=
  (mask_sum a bite_summable).hasSum

open ArithmeticFunction in
lemma density_prod (a : ℕ+) :
    HasProd (fun p => if (pp p).Coprime a then 1 - (p.val : ℂ)⁻¹ ^ 2 else 1) (density a) := by
  refine (maskSeries a bite_summable ?_ ?_).congr_fun ?_
  · simp [bite, step_one]
  · intro m n h
    simp only [bite,mob, PNat.mul_coe,
      isMultiplicative_moebius.2 (PNat.coprime_coe.mpr h), Int.cast_mul, step_mul]
    ring
  · intro p
    split
    · rw [tsum_eq_sum (s := {0,1})]
      · simp [bite, step_one]
        rw [show mob (pp p) = -1 by simp [mob, pp, moebius_apply_prime p.prop], step]
        rw [neg_mul (2:ℂ), Complex.exp_neg, two_mul, Complex.exp_add, cexp_ht]
        simp [pp]
        ring
      · intro k hk
        simp at hk
        simp [bite, mob, pp, moebius_apply_prime_pow p.prop hk.1, hk.2]
    · rfl

def saving (m : ℕ+) : ℂ :=
  ∏ p ∈ m.val.primeFactors, (p : ℂ) / (p+1)

lemma saving_one : saving 1 = 1 := by simp [saving]

lemma saving_mul {m n : ℕ+} (h : m.Coprime n) :
    saving (m*n) = saving m * saving n := by
  rw [saving,PNat.mul_coe, Nat.primeFactors_mul m.pos.ne' n.pos.ne',
    Finset.prod_union (PNat.coprime_coe.mpr h).disjoint_primeFactors]; rfl

lemma saving_pow (p : Nat.Primes) {k : ℕ} (hk : k ≠ 0) :
    saving (pp p ^ k) = (p.val : ℂ) / (p.val+1) := by
  simp [saving, pp, Nat.primeFactors_prime_pow hk p.prop]

lemma saving_le (m : ℕ+) : ‖saving m‖ ≤ 1 := by
  rw [saving,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  rw [← Nat.cast_add_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ _) (by positivity)

private lemma saving_prod (m : ℕ+) (f : ℕ → ℂ) :
    HasProd (fun p => if (pp p).Coprime m then 1 else f p.val)
      (∏ p ∈ m.val.primeFactors, f p) := by
  let g (p : m.val.primeFactors) : Nat.Primes :=
    ⟨_, (Nat.mem_primeFactors.mp p.2).1⟩
  have hg : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) e)
  rw [← hg.hasProd_iff]
  · exact (Finset.hasProd _ _).congr_fun fun p =>
      _root_.ite_eq_right (fun hc => (pp_cp _ _).mp hc (Nat.mem_primeFactors.mp p.2).2.1)
  · exact fun p hp => _root_.ite_eq_left ((pp_cp _ _).mpr fun hd =>
      hp ⟨⟨_,Nat.mem_primeFactors.mpr ⟨p.2,hd,m.pos.ne'⟩⟩,rfl⟩)

lemma density_saving {m a : ℕ+} (h : m.Coprime a) :
    density (m*a) * (m.val.totient / (m:ℂ)) = density a * saving m := by
  have ht := congrArg ((↑) : ℚ → ℂ) (Nat.totient_eq_mul_prod_factors m)
  push_cast at ht
  rw [ht, mul_div_cancel_left₀ _ (by exact_mod_cast m.pos.ne')]
  have lh := (density_prod (m*a)).mul (saving_prod m (fun p => 1-(p:ℂ)⁻¹))
  have rh := (density_prod a).mul (saving_prod m (fun p => (p:ℂ)/(p+1)))
  refine lh.unique (rh.congr_fun fun p => ?_)
  rw [cp_mul₂]
  by_cases hm : (pp p).Coprime m
  · simp [hm]
  have ha := h.coprime_dvd_left (show pp p ∣ m by
    rw [pp_cp, not_not] at hm
    exact PNat.dvd_iff.mpr hm)
  simp only [ha,hm, false_and, ↓reduceIte]
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hp' : (p.val : ℂ)+1 ≠ 0 := by exact_mod_cast p.val.succ_ne_zero
  field_simp
  ring

/-! ## Even Dirichlet series with sieve weight -/

def cash (z : ℂ) (m : ℕ+) : ℂ := s.even z m * saving m

lemma even_one (z : ℂ) : s.even z 1 = 1 := by simp [even, s.one, step_one]

lemma cash_one (z : ℂ) : s.cash z 1 = 1 := by rw [cash, s.even_one, saving_one,mul_one]

lemma cash_mul {m n : ℕ+} (h : m.Coprime n) (z : ℂ) :
    s.cash z (m*n) = s.cash z m * s.cash z n := by
  simp only [cash,even,mul_pow,s.mult (cp_sq₁.mpr (cp_sq₂.mpr h)),step_mul,saving_mul h]
  ring

lemma cash_summable {z : ℂ} (hz : 1 < z.re) :
    Summable (s.cash z) := by
  refine (s.even_summable hz).norm.of_norm_bounded fun m => ?_
  rw [cash, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (saving_le _)


/-! ## Zeta and Rankin series -/

def thinZeta (z : ℂ) : ℂ := ∑' n, mask s.N (step z) n

lemma thin_sum {z : ℂ} (hz : 1 < z.re) :
    HasSum (mask s.N (step z)) (s.thinZeta z) :=
  (mask_sum _ (step_sum hz).summable).hasSum

lemma step_re (p : Nat.Primes) (z : ℂ) :
    ‖step z (pp p)‖ = rexp (-z.re * ht (pp p)) := by
  simp [step,Complex.norm_exp]

lemma step_lt (p : Nat.Primes) {z : ℂ} (hz : 0 < z.re) :
    ‖step z (pp p)‖ < 1 := by
  rw [step_re, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith)
    (Real.log_pos (by exact_mod_cast p.prop.one_lt))

lemma step_pow_sum (p : Nat.Primes) {z : ℂ} (hz : 0 < z.re) :
    (∑' k : ℕ, step z (pp p ^ k)) = (1 - step z (pp p))⁻¹ := by
  simpa only [step_pow] using (hasSum_geometric_of_norm_lt_one (step_lt p hz)).tsum_eq

lemma zeta_prod {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p => (1 - step z (pp p))⁻¹) (riemannZeta z) := by
  refine (primeSeries (step_one z) (fun {_ _} _ => step_mul ..)
    (step_sum hz)).congr_fun fun p => ?_
  rw [step_pow_sum p (by linarith)]

def RS (z : ℂ) : ℂ := s.thinZeta (2*z) * ∑' n, s.sqCoeff z n


lemma RS_sum {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun i : Hard s.N × ℕ+ =>
      s.L i.2 ^ 2 * cexp (-z * (2 * ht i.1.1 + ht i.2))) (s.RS z) := by
  have hz' : 1 < (2*z).re := by simp; linarith
  have hk : HasSum (fun k : Hard s.N => step (2*z) k) (s.thinZeta (2*z)) :=
    hasSum_subtype_iff_indicator.mpr (s.thin_sum hz')
  refine (hk.mul (s.sq_summable hz).hasSum ?_).congr_fun fun i => ?_
  · exact (hk.summable.norm.mul_norm (s.sq_summable hz).norm).of_norm
  · simp only [step,sqCoeff,fuse]
    congr 1 <;> ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
