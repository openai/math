module
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import Mathlib.Analysis.PSeries

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Recovery.Carleman

open scoped ArithmeticFunction.Moebius
open Real

variable {p k d N m : ℕ} {t u : ℕ → ℤ}

/-- Base and exponent, both zero off prime powers. -/
def base (m : ℕ) : ℕ :=
  if IsPrimePow m then m.minFac else 0
def expo (m : ℕ) : ℕ :=
  if IsPrimePow m then m.factorization m.minFac else 0

lemma pp (hp : p.Prime) (hk : 0 < k) : IsPrimePow (p ^ k) :=
  ⟨_, _, hp.prime, hk, rfl⟩

lemma base_pow (hp : p.Prime) (hk : 0 < k) : base (p^k) = p := by
  rw [base, ite_eq_left (pp hp hk), hp.pow_minFac hk.ne']

lemma expo_pow (hp : p.Prime) (hk : 0 < k) : expo (p^k) = k := by
  rw [expo, ite_eq_left (pp hp hk), hp.pow_minFac hk.ne', hp.factorization_pow, Finsupp.single_eq_same]

/-- Target trace, indexed by integer instead of prime and exponent. -/
def tr (T : Target) (m : ℕ) : ℤ :=
  if IsPrimePow m then T.t (base m) (expo m) else 0

lemma tr_pow (T : Target) (hp : p.Prime) (hk : 0 < k) : tr T (p^k) = T.t p k := by
  rw [tr, ite_eq_left (pp hp hk), base_pow hp hk, expo_pow hp hk]

/-- Möbius inversion numerator: `expo d * a t d`. -/
def due (t : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ i ∈ (expo d).divisors, μ (expo d / i) * t (base d ^ i)

def a (t : ℕ → ℤ) (d : ℕ) : ℚ := due t d / (expo d : ℚ)

/-- At `m = p^k`, the sum of `due t (p^j)` over divisors `j ∣ k` with
`p^j < N`: part canceled by corrections. -/
def debt (t : ℕ → ℤ) (N m : ℕ) : ℤ :=
  ∑ j ∈ (expo m).divisors, if base m ^ j < N then due t (base m ^ j) else 0

/-- Coefficient of the corrected series. -/
def b (T : Target) (N m : ℕ) : ℝ :=
  log (base m) / m * (- (tr T m : ℝ) + debt (tr T) N m)

lemma due_pow (hp : p.Prime) (hk : 0 < k) :
    due t (p^k) = ∑ i ∈ k.divisors, μ (k / i) * t (p^i) := by
  rw [due, expo_pow hp hk, base_pow hp hk]

lemma due_zero (h : ¬ IsPrimePow d) : due t d = 0 := by simp [due, expo, h]
lemma a_zero (h : ¬ IsPrimePow d) : a t d = 0 := by simp [a, due_zero h]
lemma debt_zero (h : ¬ IsPrimePow m) : debt t N m = 0 := by simp [debt, expo, h]

lemma expo_mul_a (t : ℕ → ℤ) (d : ℕ) : expo d * a t d = due t d := by
  by_cases h : IsPrimePow d
  · obtain ⟨_, _, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp h
    rw [a, expo_pow hp hk]
    field_simp
  · simp [due_zero h, a_zero h]

private lemma divisor_le {i : ℕ} (hi : i ∈ k.divisors) : i ≤ k :=
  let h := Nat.mem_divisors.mp hi
  Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1

lemma divisor_pow_le {i : ℕ} (hi : i ∈ (expo d).divisors) : base d ^ i ≤ d := by
  by_cases h : IsPrimePow d
  · obtain ⟨_, _, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp h
    rw [expo_pow hp hk] at hi
    rw [base_pow hp hk]
    exact pow_le_pow_right₀ hp.one_lt.le (divisor_le hi)
  · simp [expo, h] at hi

lemma due_congr (h : ∀ m < N, t m = u m) (hd : d < N) : due t d = due u d :=
  Finset.sum_congr rfl fun _ hi => congrArg _ (h _ ((divisor_pow_le hi).trans_lt hd))

lemma a_congr (h : ∀ m < N, t m = u m) (hd : d < N) : a t d = a u d := by
  rw [a, due_congr h hd, ← a]

lemma debt_congr (h : ∀ m < N, t m = u m) (m : ℕ) : debt t N m = debt u N m := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact due_congr h ‹_›
  · rfl

lemma debt_exact (h : IsPrimePow m) (hm : m < N) : debt t N m = t m := by
  rw [debt, Finset.sum_congr rfl
    (fun j hj ↦ ite_eq_left ((divisor_pow_le hj).trans_lt hm))]
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp h
  rw [expo_pow hp hk, base_pow hp hk]
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i ↦ due t (p^i)) (g := fun i ↦ t (p^i))).mpr _ _ hk
  intro j hj
  rw [due_pow hp hj]
  simp only [Int.cast_id]
  exact Nat.sum_divisorsAntidiagonal' (fun i j ↦ μ i * t (p^j))

lemma b_vanish (T : Target) (hm : m < N) : b T N m = 0 := by
  by_cases h : IsPrimePow m
  · simp [b, debt_exact h hm]
  · simp [b, base, h]

/-! ## Size estimates -/

private lemma geom {q : ℝ} (hq : 4 ≤ 3*q) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), q^i) ≤ 4 * q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hq (pow_nonneg (by linarith : 0 ≤ q) n)]

private lemma sqrt_pow {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : √(x^i) = (√x)^i := by
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast_mul hx, mul_comm, rpow_mul_natCast hx]

private lemma sqrt_div_sum (d : ℕ) :
    ∑ i ∈ (expo d).divisors, √(base d ^ i : ℕ) ≤ 4 * √d := by
  by_cases h : IsPrimePow d
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp h
    simp only [base_pow hp hk, expo_pow hp hk, Nat.cast_pow, sqrt_pow (Nat.cast_nonneg _)]
    have hq : 4 ≤ 3 * √p := by
      nlinarith [sqrt_nonneg p, sq_sqrt (Nat.cast_nonneg p),
        show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (geom hq k)
    · exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (divisor_le hi))
    · intros; positivity
  · simp only [expo, ite_eq_right h, Nat.divisors_zero, Finset.sum_empty]
    positivity

private lemma geometric_bound {d : ℕ} {f : ℕ → ℤ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, |(f i : ℝ)| ≤ A * √(base d ^ i : ℕ)) :
    |((∑ i ∈ (expo d).divisors, f i : ℤ) : ℝ)| ≤ (A * 4) * √d := by
  rw [Int.cast_sum, mul_assoc]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum fun i _ => h i)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sqrt_div_sum d) hA

private lemma due_bound {A : ℝ} (hA : 0 ≤ A) (h : ∀ d, |(t d : ℝ)| ≤ A * √d) (d : ℕ) :
    |(due t d : ℝ)| ≤ (A * 4) * √d := by
  apply geometric_bound hA
  intro i
  rw [Int.cast_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)).trans (h _)

def amp (T : Target) : ℝ := 2*T.g + 1

lemma amp_pos (T : Target) : 0 < amp T := by unfold amp; positivity

lemma tr_bound (T : Target) (d : ℕ) : |(tr T d : ℝ)| ≤ amp T * √d := by
  unfold amp
  by_cases h : IsPrimePow d
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp h
    rw [tr_pow T hp hk, Nat.cast_pow, sqrt_pow (Nat.cast_nonneg _)]
    exact (T.trace_bound p k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [tr, ite_eq_right h, Int.cast_zero, abs_zero]; positivity

lemma a_bound (T : Target) (d : ℕ) :
    |(a (tr T) d : ℝ)| ≤ amp T * 4 * √d := by
  apply le_trans _ (due_bound (amp_pos T).le (tr_bound T) d)
  simp only [a, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ expo d by positivity)]
  rcases Nat.eq_zero_or_pos (expo d) with e|e
  · rw [e, Nat.cast_zero, div_zero]
    positivity
  · exact div_le_self (abs_nonneg _) (by exact_mod_cast e)

lemma b_bound (T : Target) (N m : ℕ) :
    |b T N m| ≤ 17 * amp T * log m / √m := by
  let A := amp T
  let C := A + A*4*4
  rw [show 17 * amp T = C by unfold C A; ring]
  have h := tr_bound T
  have hA : 0 < A := amp_pos T
  have hC : 0 < C := by unfold C; positivity
  have hd : |(debt (tr T) N m : ℝ)| ≤ A*4*4 * √m := by
    apply geometric_bound (by positivity)
    intro j
    split
    · exact due_bound hA.le h _
    · rw [Int.cast_zero, abs_zero]
      positivity
  have hn := log_natCast_nonneg m
  by_cases hm : IsPrimePow m
  · have hl : log (base m) ≤ log m := by
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hm
      rw [base_pow hp hk]
      exact log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast le_self_pow₀ hp.one_lt.le hk.ne')
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
    rw [b, abs_mul, abs_of_nonneg (div_nonneg (log_natCast_nonneg _) hm0.le)]
    calc
      _ ≤ log m / m * (A * √m + A*4*4 * √m) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact h _) hd)
      _ = _ := by rw [← add_mul]; change _ * (C * _) = _; field_simp; rw [sq_sqrt hm0.le]
  · simp only [b, base, ite_eq_right hm, Nat.cast_zero, log_zero, zero_div, zero_mul, abs_zero]
    positivity

lemma rpow_tsum {p : ℝ} (hp : p < -1) :
    ∑' k : ℕ, ((k+1 : ℕ) : ℝ)^p ≤ 1 + -1 / (p + 1) := by
  rw [((summable_nat_add_iff 1).mpr (summable_nat_rpow.mpr hp)).tsum_eq_zero_add,
    zero_add, Nat.cast_one, one_rpow]
  refine add_le_add le_rfl ((AntitoneOn.tsum_comp_add_le_integral (f := fun x => x^p) 1
    ?_ (integrableOn_Ioi_rpow_of_lt hp (by positivity)) ?_).trans ?_)
  · intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hx) hxy (by linarith)
  · intro x hx
    exact rpow_nonneg (lt_trans (by positivity) hx).le _
  · rw [integral_Ioi_rpow_of_lt hp (by positivity), Nat.cast_one, one_rpow]

lemma one_mass (T : Target) (N : ℕ) :
    Summable (fun m => |b T N m| / m) ∧ ∑' m, |b T N m| / m ≤ 340 * amp T := by
  let A := 17 * amp T
  have hA : 0 < A := mul_pos (by norm_num) (amp_pos T)
  have hb := b_bound T
  let f (m : ℕ) := A*4*(m:ℝ)^(-5/4 : ℝ)
  have hf : Summable f :=
    (summable_nat_rpow.mpr (show (-5/4 : ℝ) < -1 by norm_num)).mul_left (A*4)
  have h : ∀ m, |b T N m| / m ≤ f m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · unfold f; rw [Nat.cast_zero, div_zero]; positivity
    have hm0 : (0 : ℝ) < m := by positivity
    calc
      _ ≤ A * log m / √m / m := div_le_div_of_nonneg_right (hb _ _) hm0.le
      _ ≤ A * (m^(1/4 : ℝ) / (1/4 : ℝ)) / √m / m := by
        gcongr
        exact log_le_rpow_div hm0.le (by norm_num)
      _ = f m := by
        unfold f
        rw [show (-5/4 : ℝ) = 1/4-1/2-1 by norm_num,
          rpow_sub hm0, rpow_sub hm0, rpow_one, sqrt_eq_rpow]
        ring
  have hs := hf.of_nonneg_of_le (fun _ => by positivity) h
  refine ⟨hs, (hs.tsum_le_tsum h hf).trans ?_⟩
  rw [hf.tsum_eq_zero_add]
  simp only [f, Nat.cast_zero, zero_rpow (by norm_num : (-5/4:ℝ) ≠ 0), mul_zero,
    zero_add, tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (rpow_tsum (by norm_num)) (by positivity)).trans ?_
  unfold A; exact le_of_eq (by ring)

/-! ## Reindexing the correction expansion -/

private def Fires (d m : ℕ) : Prop := IsPrimePow d ∧ ∃ l : ℕ, m = d^(l+1)

private lemma Fires.base_eq (h : Fires d m) : base d = base m := by
  obtain ⟨hd,l,rfl⟩ := h
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hd
  rw [base_pow hp hk, ← pow_mul, base_pow hp (by positivity)]

private lemma Fires.inv (h : Fires d m) :
    expo d ∈ (expo m).divisors ∧ base m ^ expo d = d := by
  obtain ⟨hd,l,rfl⟩ := h
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hd
  rw [← pow_mul, expo_pow hp hk, expo_pow hp (by positivity), base_pow hp (by positivity)]
  exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, by positivity⟩, rfl⟩

private lemma fires_fwd {i : ℕ} (hi : i ∈ (expo m).divisors) :
    Fires (base m ^ i) m ∧ expo (base m ^ i) = i := by
  by_cases h : IsPrimePow m
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff m).mp h
    rw [expo_pow hp hk] at hi
    rw [base_pow hp hk]
    have hi0 := Nat.pos_of_mem_divisors hi
    refine ⟨⟨pp hp hi0, k / i - 1, ?_⟩, expo_pow hp hi0⟩
    rw [Nat.sub_add_cancel (Nat.div_pos (divisor_le hi) hi0),
      ← pow_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1]
  · simp [expo,h] at hi

open scoped Classical in
private lemma debt_eq (t : ℕ → ℤ) (N m : ℕ) :
    debt t N m = ∑ d ∈ Finset.range N, if Fires d m then due t d else 0 := by
  rw [debt, ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (base m ^ ·) expo <;>
    simp only [Finset.mem_filter, Finset.mem_range] <;>
    rintro i ⟨hi,hi'⟩
  · exact ⟨hi', (fires_fwd hi).1⟩
  · exact ⟨hi'.inv.1, hi'.inv.2.symm ▸ hi⟩
  · exact (fires_fwd hi).2
  · exact hi'.inv.2
  · trivial

end BSDSpec.Recovery.Carleman

/-! ## Dirichlet series for the corrected derivative -/

namespace BSDSpec.Recovery.Carleman

open Complex
open scoped Classical

variable {m d N : ℕ} {z : ℂ}

/-- Local variable for prime-power correction. -/
def twist (m : ℕ) (z : ℂ) : ℂ := exp (-(1+z) * Real.log m)

/-- One local correction, before multiplication by `a`. -/
def train (d : ℕ) (z : ℂ) : ℂ :=
  Real.log d * twist d z / (1 - twist d z)

def correction (t : ℕ → ℤ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.range N, (a t d : ℂ) * train d z

lemma correction_congr {t u : ℕ → ℤ} (h : ∀ m < N, t m = u m) (z : ℂ) :
    correction t N z = correction u N z := by
  apply Finset.sum_congr rfl
  intro d hd
  rw [a_congr h (Finset.mem_range.mp hd)]

def Q (T : Target) (N : ℕ) (z : ℂ) : ℂ :=
  T.Q z + correction (tr T) N z

lemma twist_pow (d k : ℕ) (z : ℂ) : twist (d^k) z = (twist d z)^k := by
  simp only [twist, Nat.cast_pow, Real.log_pow, ofReal_mul, ofReal_natCast]
  rw [← exp_nat_mul, mul_left_comm]

lemma norm_twist (d : ℕ) (z : ℂ) :
    ‖twist d z‖ = Real.exp (-(1+z.re)*Real.log d) := by
  simp only [twist, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re, add_re, one_re]

lemma twist_small (hd : 1 < d) (hz : -1/2 ≤ z.re) : ‖twist d z‖ ≤ 3/4 := by
  rw [norm_twist]
  have hlog : Real.log 2 ≤ Real.log d :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  calc
    _ ≤ Real.exp (-(1+z.re)*Real.log 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by linarith))
    _ ≤ Real.exp (-(Real.log 2/2)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (show (1:ℝ)<2 by norm_num)])
    _ = (Real.sqrt 2)⁻¹ := by rw [Real.exp_neg, Real.exp_half, Real.exp_log (by norm_num)]
    _ ≤ _ := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

private lemma due_log (t : ℕ → ℤ) (h : Fires d m) :
    (due t d : ℂ) * Real.log (base m) = (a t d : ℂ) * Real.log d := by
  rw [← h.base_eq]
  have he := congrArg (fun x : ℚ => (x : ℂ)) (expo_mul_a t d)
  push_cast at he
  rw [← he]
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp h.1
  rw [expo_pow hp hk, base_pow hp hk, Nat.cast_pow, Real.log_pow, ofReal_mul, ofReal_natCast]
  ring

private lemma local_series (t : ℕ → ℤ) (d : ℕ) (hz : -1/2 ≤ z.re) :
    HasSum (fun m => ((if Fires d m then due t d else 0 : ℤ) : ℂ) *
      Real.log (base m) * twist m z)
      ((a t d : ℂ) * train d z) := by
  by_cases hd : IsPrimePow d
  swap
  · simp only [due_zero hd, a_zero hd, ite_self, Int.cast_zero, Rat.cast_zero, zero_mul]
    exact hasSum_zero
  let f (l : ℕ) := d^(l+1)
  have hf : Function.Injective f :=
    (pow_right_strictMono₀ hd.one_lt).injective.comp Nat.succ_injective
  have hs := hasSum_geometric_of_norm_lt_one
    ((twist_small hd.one_lt hz).trans_lt (by norm_num))
  apply (hf.hasSum_iff ?_).mp
  · convert! hs.mul_left ((a t d : ℂ) * Real.log d * twist d z) using 1
    · funext l
      have h : Fires d (f l) := ⟨hd,l,rfl⟩
      dsimp only [Function.comp_apply]
      rw [ite_eq_left h, due_log t h]
      unfold f; rw [twist_pow, pow_succ']
      ring
    · unfold train
      ring
  · intro m hm
    have hn : ¬ Fires d m := by
      rintro ⟨-,l,rfl⟩
      exact hm ⟨l,rfl⟩
    simp [hn]

private lemma correction_series (t : ℕ → ℤ) (N : ℕ) (hz : -1/2 ≤ z.re) :
    HasSum (fun m => (debt t N m : ℂ) * Real.log (base m) * twist m z)
      (correction t N z) := by
  simp only [debt_eq, Int.cast_sum, Finset.sum_mul]
  exact hasSum_sum fun d _ => local_series t d hz

private lemma initial_series (T : Target) (hz : 1/2 < z.re) :
    HasSum (fun m => -(tr T m : ℂ) * Real.log (base m) * twist m z) (T.Q z) := by
  let f (i : Nat.Primes × ℕ) := (i.1 : ℕ) ^ (i.2+1)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective
  apply (hf.hasSum_iff ?_).mp
  · apply (T.hasSum_Q z hz).congr_fun
    rintro ⟨p,k⟩
    dsimp only [Function.comp_apply, f, Sonar.atom, Sonar.time, Sonar.size, Target.pitch]
    have hm0 : 0 < (((p:ℕ)^(k+1):ℕ):ℝ) := by
      exact_mod_cast pow_pos p.prop.pos _
    rw [tr_pow T p.prop k.succ_pos, base_pow p.prop k.succ_pos, twist, neg_add, add_mul,
      neg_one_mul, exp_add, exp_neg, ← ofReal_exp, Real.exp_log hm0, ofReal_natCast]
    ring
  · intro m hm
    have hn : ¬ IsPrimePow m := by
      intro h
      obtain ⟨i,hi⟩ := Nat.Primes.prodNatEquiv.surjective ⟨m,h⟩
      exact hm ⟨i,congrArg Subtype.val hi⟩
    rw [tr, ite_eq_right hn, Int.cast_zero, neg_zero, zero_mul, zero_mul]

lemma hasSum_Q (T : Target) (N : ℕ) (hz : 1/2 < z.re) :
    HasSum (fun m => (b T N m : ℂ) * exp (-z * Real.log m)) (Q T N z) := by
  refine ((initial_series T hz).add
    (correction_series (tr T) N (by linarith))).congr_fun ?_
  intro m
  by_cases hm : IsPrimePow m
  · have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm.pos
    rw [twist, neg_add, add_mul, neg_one_mul, exp_add, exp_neg,
      ← ofReal_exp, Real.exp_log hm0, b]
    push_cast
    ring
  · simp [b, base, hm]

lemma Q_decay (T : Target) (N : ℕ) (z : ℂ) (hN : 2 ≤ N) (hz : 1 ≤ z.re) :
    ‖Q T N z‖ ≤ (340 * amp T) * Real.exp ((1 - z.re) * Real.log N) := by
  let e := Real.exp ((1 - z.re) * Real.log N)
  apply le_trans _ (mul_le_mul_of_nonneg_right (one_mass T N).2 (Real.exp_pos _).le)
  apply (hasSum_Q T N (z := z) (by linarith)).norm_le_of_bounded
    ((one_mass T N).1.hasSum.mul_right e)
  intro m
  by_cases hm : m < N
  · simp [b_vanish T hm]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast le_of_not_gt hm
  have hm0 := hN0.trans_le hmN
  simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, mul_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, neg_re]
  rw [show -z.re * Real.log m = -(Real.log m) + (1-z.re)*Real.log m by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hm0, div_eq_mul_inv, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.log_le_log hN0 hmN) (by linarith))

end BSDSpec.Recovery.Carleman

end OAI.NumberTheory.BirchSwinnertonDyer
