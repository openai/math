module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Charters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Through
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Binomial estimates through all places

`Tax`: single-coefficient log-cost after conjugation, directly on ℂ.
Track archimedean losses via the spike bill as usual.

`tax_choose`: for exponent m/e with m integer, the j-th binomial
coefficient costs
* at archimedean places, |m|/e+j;
* at finite places, 2j times the cost of dividing by e.

`tax_binomial`: for series 1+… with coefficient costs slope a,
the m/e power has corresponding bounds (slope adds arch constant
and 2 times the division cost; intercept |m|/e at infinity).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Finset Real

@[expose] def Tax (v : Place ℚ) (g : GalAbs ℚ) (x : ℂ) (a : ℝ) : Prop :=
  cash v g x ≤ exp a

variable {v : Place ℚ} {g : GalAbs ℚ} {a b : ℝ}

namespace Tax
variable {x y : ℂ}

lemma mono (h : Tax v g x a) (hab : a ≤ b) : Tax v g x b :=
  le_trans h (exp_le_exp.mpr hab)

lemma zero : Tax v g 0 a := by simp [Tax,(exp_pos _).le]

lemma one : Tax v g 1 0 := by simp [Tax]

lemma mul (h : Tax v g x a) (k : Tax v g y b) :
    Tax v g (x*y) (a+b) := by
  rw [Tax,map_mul,exp_add]
  exact mul_le_mul h k (AbsoluteValue.nonneg ..) (exp_pos _).le

variable {ι : Type*} {s : Finset ι} {f : ι → ℂ}

lemma sum_weight (w : ι → ℝ)
    (hf : ∀ i ∈ s, Tax v g (f i) (a + spike v * w i))
    (hw : ∑ i ∈ s, exp (w i) ≤ exp b) :
    Tax v g (∑ i ∈ s, f i) (a + spike v * b) := by
  cases v with
  | finite v =>
    simp only [spike_fin,zero_mul,add_zero] at hf ⊢
    exact Radius.sum_le (cash_nonarch _ _) (exp_pos _).le hf
  | infinite v =>
    simp only [spike_inf,one_mul, Tax, exp_add] at hf ⊢
    refine ((AbsoluteValue.sum_le ..).trans (sum_le_sum hf)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (exp_pos _).le

lemma sum (hf : ∀ i ∈ s, Tax v g (f i) a) (hs : s.card ≤ exp b) :
    Tax v g (∑ i ∈ s, f i) (a + spike v * b) :=
  sum_weight (fun _ => 0) (by simpa) (by simpa)

end Tax

/-- Finite geometric allowance. -/
def leak (d : ℝ) := log ((1 - exp (-d))⁻¹)

lemma exp_leak {d : ℝ} (hd : 0 < d) :
    exp (leak d) = (1 - exp (-d))⁻¹ := by
  have : exp (-d) < 1 := by simpa
  exact exp_log (inv_pos.mpr (sub_pos.mpr this))

lemma leak_nonneg {d : ℝ} (hd : 0 < d) : 0 ≤ leak d := by
  rw [← one_le_exp_iff, exp_leak hd, one_le_inv₀]
  · exact sub_le_self _ (exp_pos _).le
  · exact sub_pos.mpr (by simpa)

lemma leak_one : leak 1 ≤ 1 := by
  rw [← exp_le_exp, exp_leak zero_lt_one, inv_le_comm₀ (by simp) (exp_pos _), exp_neg]
  have : (exp 1)⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    simpa [one_add_one_eq_two] using add_one_le_exp 1
  linarith

lemma geom_sum {ι : Type*} (s : Finset ι) (N : ι → ℤ)
    (hi : Function.Injective N) (hn : ∀ i ∈ s, 0 ≤ N i)
    {d : ℝ} (hd : 0 < d) :
    ∑ i ∈ s, exp (-(N i * d)) ≤ exp (leak d) := by
  let n i := (N i).toNat
  have he i (h : i ∈ s) : (n i : ℤ) = N i := Int.toNat_of_nonneg (hn i h)
  have inj : Set.InjOn n s := fun i hi' j hj' e =>
    hi (by rw [← he i hi', ← he j hj', e])
  have h := hasSum_geometric_of_lt_one (exp_pos (-d)).le (by simpa)
  rw [exp_leak hd, ← h.tsum_eq]
  refine le_trans ?_ (h.summable.sum_le_tsum (s.image n) (by intros; positivity))
  rw [sum_image inj]
  exact sum_le_sum fun i hi => by rw [← exp_nat_mul, ← he i hi]; simp

lemma Tax.geom {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (N : ι → ℤ) (hi : Function.Injective N) (hn : ∀ i ∈ s, 0 ≤ N i)
    {d : ℝ} (hd : 0 < d)
    (hf : ∀ i ∈ s, Tax v g (f i) (a - spike v * (N i * d))) :
    Tax v g (∑ i ∈ s, f i) (a + spike v * leak d) :=
  sum_weight _ (by simpa [sub_eq_add_neg]) (geom_sum s N hi hn hd)

open Radius Laurent
private lemma norm_choose (z : ℂ) (j : ℕ) :
    ‖Ring.choose z j‖ ≤ exp (‖z‖+j) := by
  have h : (j.factorial:ℝ) * ‖Ring.choose z j‖ ≤ (‖z‖+j)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := congrArg norm (choose_next z j)
      rw [norm_mul,norm_mul, ← Nat.cast_succ,Complex.norm_natCast] at e
      rw [Nat.factorial_succ,Nat.cast_mul,mul_comm _ (j.factorial:ℝ),mul_assoc,e,← mul_assoc,
        pow_succ]
      refine mul_le_mul (ih.trans (by gcongr; omega)) ((norm_sub_le _ _).trans ?_)
        (norm_nonneg _) (by positivity)
      rw [Complex.norm_natCast]; gcongr; omega
  exact ((le_div_iff₀' (by positivity)).mpr h).trans (pow_div_factorial_le_exp _ (by positivity) j)

lemma choose_fixed (σ : ℂ →+* ℂ) (m : ℤ) (e j : ℕ) :
    σ (Ring.choose ((m:ℂ) / e) j) = Ring.choose ((m:ℂ) / e) j := by
  rw [Ring.map_choose, map_div₀, map_intCast, map_natCast]

lemma tax_choose (v : Place ℚ) (g : GalAbs ℚ)
    (m : ℤ) (e j : ℕ) (he : 0 < e) :
    Tax v g (Ring.choose ((m:ℂ) / e) j)
      (spike v * |(m:ℝ)/e| + (spike v + 2*duty e v)*j) := by
  cases v with
  | finite v =>
    rw [spike_fin,duty_fin _ _ g]
    simpa [Tax] using choose_cost (cash_nonarch v g) he m j
  | infinite =>
    rw [spike_inf,duty_arch,Tax,cash_arch,choose_fixed]
    simpa [abs_div] using norm_choose ((m:ℂ)/e) j

variable {f : ℂ → ℂ}

private lemma power_cost (hs : Starts 1 f)
    (hf : ∀ n, Tax v g (coeff n f) (a*n))
    (k : ℕ) (n : ℤ) :
    Tax v g (coeff n (f^k)) ((a+spike v)*n) := by
  have h0 (j : ℕ) : Starts 0 (f^j) := by
    induction j with
    | zero => rw [pow_zero]; exact starts_unit_one
    | succ j ih => rw [pow_succ]; exact (ih.mul hs).weaken (by decide)
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    change Tax _ _ (coeff n (fun _ => 1)) _
    rw [coeff_const]
    split
    · subst n; simpa using (Tax.one (v := v) (g := g))
    · exact Tax.zero
  | succ k ih =>
    rw [pow_succ,conv (h0 k) hs]
    refine (Tax.geom (a := (a+spike v)*n - spike v) (· - 1) sub_left_injective
      (fun _ hi => sub_nonneg.mpr (mem_Icc.mp hi).1) zero_lt_one ?_).mono ?_
    · intro i _
      refine ((ih (n-i)).mul (hf i)).mono ?_
      push_cast; exact le_of_eq (by ring)
    · have h : spike v * leak 1 ≤ spike v :=
        mul_le_of_le_one_right (spike_nonneg v) leak_one
      linarith

lemma bin_analytic (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1) (x : ℂ) :
    AnalyticAt ℂ (fun z => (f z)^x) 0 :=
  ha.cpow analyticAt_const (by simp [h0])

private lemma bin_coeff (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1) (x : ℂ) (n : ℕ) :
    coeff n (fun z => (f z)^x) =
      ∑ j ∈ range (n+1), Ring.choose x j * coeff n ((f-1)^j) := by
  let F (z : ℂ) := (1+z)^x
  have hF : AnalyticAt ℂ F 0 := bin_analytic
    (analyticAt_const.add analyticAt_id) (by simp) _
  have h : AnalyticAt ℂ (f-1) 0 := ha.sub analyticAt_const
  have hz : (f-1) 0 = 0 := by simp [h0]
  rw [show (fun z => (f z)^x) = F ∘ (f-1) by ext; simp [F], ← coeff_series,
    series_comp hF h hz, coeff_subst_range ((constantCoeff_series h).trans hz)]
  simp_rw [← series_pow h,coeff_series]
  exact sum_congr rfl (fun j _ => congrArg (· * _) (coeff_binomial x j))

lemma tax_binomial (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (hf : ∀ n, Tax v g (coeff n f) (a*n))
    (m : ℤ) (e : ℕ) (he : 0 < e) (n : ℤ) :
    Tax v g (coeff n (fun z => (f z)^((m:ℂ)/e)))
      (spike v * |(m:ℝ)/e| + (a + 3*spike v + 2*duty e v)*n) := by
  by_cases hn : n < 0
  · rw [coeff_negative (bin_analytic ha h0 _) hn]; exact Tax.zero
  obtain ⟨n,rfl⟩ : ∃ j : ℕ, n = j := ⟨n.toNat,by omega⟩
  have hs := starts_one_sub (starts_holo ha) ((coeff_zero ha).trans h0)
  have h₁ i : Tax v g (coeff i (f-1)) (a*i) := by
    by_cases h : i = 0
    · rw [hs.coeff_eq_zero (by omega)]; exact Tax.zero
    rw [map_sub,show coeff i 1 = 0 from (coeff_const _ _).trans (_root_.ite_eq_right h),sub_zero]
    exact hf i
  rw [bin_coeff ha h0]
  have hcost : 0 ≤ spike v + 2*duty e v :=
    add_nonneg (spike_nonneg v) (mul_nonneg (by norm_num) (duty_nonneg e v))
  refine (Tax.sum (b := n) (a := spike v * |(m:ℝ)/e| +
      (spike v + 2*duty e v)*n + (a+spike v)*(n:ℤ)) ?_ (by simpa using add_one_le_exp n)).mono ?_
  · intro j hj
    have : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact (((tax_choose v g m e j he).mono (by gcongr)).mul (power_cost hs h₁ j n))
  · push_cast; exact le_of_eq (by ring)

/-- Coefficient invariance. -/
@[expose] def Keeps (σ : ℂ →+* ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ n, σ (coeff n f) = coeff n f

namespace Keeps
variable {σ : ℂ →+* ℂ} {k : ℂ → ℂ}

lemma congr (hf : Keeps σ f) (h : f =ᶠ[nhdsWithin (0:ℂ) {0}ᶜ] k) :
    Keeps σ k :=
  fun n => by rw [← coeff_congr n h,hf]

lemma const {x : ℂ} (h : σ x = x) : Keeps σ (fun _ => x) :=
  fun _ => by rw [coeff_const]; split <;> simp [h]

lemma one : Keeps σ 1 := const (map_one σ)

lemma sub (hf : Keeps σ f) (hk : Keeps σ k) : Keeps σ (f-k) :=
  fun _ => by rw [map_sub,map_sub,hf,hk]

lemma mul (hf : Keeps σ f) (hk : Keeps σ k)
    (ha : AnalyticAt ℂ f 0) (hb : AnalyticAt ℂ k 0) : Keeps σ (f*k) := by
  intro
  rw [conv (starts_holo ha) (starts_holo hb),map_sum]
  exact sum_congr rfl (fun _ _ => by rw [map_mul,hf,hk])

lemma pow (hf : Keeps σ f) (ha : AnalyticAt ℂ f 0) (i : ℕ) :
    Keeps σ (f^i) := by
  induction i with
  | zero => simpa using (one (σ := σ))
  | succ i ih => rw [pow_succ]; exact ih.mul hf (ha.pow _) ha

lemma binomial (hf : Keeps σ f) (ha : AnalyticAt ℂ f 0)
    (h0 : f 0 = 1) (m : ℤ) (e : ℕ) :
    Keeps σ (fun z => (f z)^((m:ℂ)/e)) := by
  intro n
  by_cases hn : n < 0
  · rw [coeff_negative (bin_analytic ha h0 _) hn,map_zero]
  obtain ⟨n,rfl⟩ : ∃ j : ℕ, n = j := ⟨n.toNat,by omega⟩
  rw [bin_coeff ha h0,map_sum]
  exact sum_congr rfl fun _ _ => by
    rw [map_mul,choose_fixed,(hf.sub one).pow (ha.sub analyticAt_const)]

lemma comp_pow (hf : Keeps σ f) (ha : MeromorphicAt f 0) {e : ℕ} (he : 0 < e) :
    Keeps σ (fun z => f (z^e)) := by
  intro n
  rw [coeff_pow ha he]; split
  · exact hf _
  · exact map_zero _

lemma shift (hf : Keeps σ f) (m : ℤ) : Keeps σ (Radius.shift m f) :=
  fun _ => by rw [coeff_shift', hf]

end Keeps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
