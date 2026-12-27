module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Consts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LogJet
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Vandermonde

/-!
Expansion and Bernoulli identities with truncated logarithms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common.Hodge PowerSeries Finset

variable {R S : Type*} [CommRing R] [CommRing S] {t : ℕ}

/-! ## Nilpotent evaluation -/

section Eval

variable (j : S →+* R) {x : R} (hx : x ^ (t+1) = 0)

include hx in
private def nilEval : S⟦X⟧ →+* R where
  toFun f := Polynomial.eval₂RingHom j x (trunc (t+1) f)
  map_one' := by rw [trunc_one, map_one]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]
  map_mul' f g := by
    have h : Polynomial.X ^ (t+1) ∣ trunc (t+1) (f*g) - trunc (t+1) f * trunc (t+1) g := by
      refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
      rw [Polynomial.coeff_sub, coeff_trunc, _root_.ite_eq_left hi, sub_eq_zero,
        coeff_mul_eq_coeff_trunc_mul_trunc f g hi, ← Polynomial.coe_mul, Polynomial.coeff_coe]
    have d := map_dvd (Polynomial.eval₂RingHom j x) h
    rw [map_pow, show (Polynomial.eval₂RingHom j x) Polynomial.X = x by simp,
      hx, zero_dvd_iff, map_sub, map_mul (Polynomial.eval₂RingHom j x), sub_eq_zero] at d
    exact d

private lemma nilEval_eq (f : S⟦X⟧) :
    nilEval j hx f = ∑ i ∈ range (t+1), j (coeff i f) * x ^ i :=
  eval₂_trunc_eq_sum_range ..

private lemma nilEval_C (a : S) : nilEval j hx (C a) = j a := by
  simp [nilEval]

private lemma nilEval_X : nilEval j hx X = x := by
  cases t with
  | zero => simp [nilEval, show x = 0 by simpa using hx]
  | succ t => simp [nilEval]

end Eval

/-! ## Euler derivatives -/

section

variable {K : Type*} [Field K] [CharZero K]

private lemma diff (f g : K⟦X⟧) (h : X * d⁄dX f = f * g) (t : ℕ) :
    X * d⁄dX (logJet (t+1) f) = g - (1 - f)^t * g := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e :
        (-1)^(t+1+1) * Ring.inverse (↑(t+1 : ℕ) : K⟦X⟧) * (f-1)^(t+1) =
          C (-Ring.inverse (↑(t+1 : ℕ) : K)) * (1-f)^(t+1) := by
      rw [map_neg, map_inverse_natCast (NatUnits.field K), pow_succ,
        show 1-f = -1 * (f-1) by ring, mul_pow]
      ring
    have mul :
        C (-Ring.inverse (↑(t+1 : ℕ) : K)) * (↑(t+1 : ℕ) : K⟦X⟧) = -1 := by
      rw [map_neg, neg_mul, map_inverse_natCast (NatUnits.field K),
        Ring.inverse_mul_cancel _ (natUnits K _ (by omega))]
    rw [logJet_succ, e, map_add, mul_add, ih, Derivation.leibniz, derivative_C, smul_zero,
      add_zero, derivative_pow, Nat.add_sub_cancel, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, ← mul_assoc (C _), ← mul_assoc (C _), mul, pow_succ]
    linear_combination (1-f)^t * h

private lemma coeff_log (f g : K⟦X⟧) (hf : constantCoeff f = 1)
    (h : X * d⁄dX f = f * g) {i : ℕ} (hi : i ≤ t) :
    i * coeff i (logJet (t+1) f) = coeff i g := by
  have cg : constantCoeff g = 0 := by simpa [hf] using congrArg constantCoeff h.symm
  have d : X^(t+1) ∣ (1 - f)^t * g := by
    rw [pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hf])) _) (X_dvd_iff.mpr cg)
  have e := congrArg (coeff i) (diff f g h t)
  rw [map_sub, X_pow_dvd_iff.mp d i (by omega), sub_zero] at e
  rw [← e]
  cases i with
  | zero => simp
  | succ i => simp [coeff_derivative, mul_comm]

private lemma coeff_logexp {i : ℕ} (hi : i ≤ t) :
    coeff i (logJet (t+1) (exp ℚ)) = coeff i X := by
  rcases eq_or_ne i 0 with rfl | h
  · simp [map_logJet (natUnits ℚ)]
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr h)
  rw [coeff_log _ X (by simp) (by rw [derivative_exp, mul_comm]) hi, coeff_X]
  split
  · subst i; simp
  · simp

end

section Bern

variable (p : Nat.Primes)

private def mean : ℚ⟦X⟧ :=
  C ((p.val : ℚ)⁻¹) * ∑ i ∈ range p.val, exp ℚ ^ i

private lemma mean_ct : constantCoeff (mean p) = 1 := by
  have : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  simp [mean, this]

private lemma mean_diff :
    X * d⁄dX (mean p) = mean p *
      (rescale (p.val : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ) := by
  have h : mean p * (exp ℚ - 1) = C ((p.val : ℚ)⁻¹) * (exp ℚ ^ p.val - 1) := by
    rw [mean, mul_assoc, geom_sum_mul]
  have d := congrArg (derivative (R := ℚ)) h
  rw [Derivation.leibniz, Derivation.leibniz _ (C _), derivative_C, smul_zero, add_zero,
    map_sub, map_sub, Derivation.map_one_eq_zero, sub_zero, sub_zero, derivative_pow,
    derivative_exp, mul_assoc (p.val : ℚ⟦X⟧), ← pow_succ, Nat.sub_add_cancel p.prop.pos] at d
  simp only [smul_eq_mul] at d
  have b := bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have e := congrArg (rescale (p.val : ℚ)) b
  rw [map_mul, map_sub, map_one, map_mul, rescale_X, map_natCast,
    ← exp_pow_eq_rescale_exp] at e
  have ne : exp ℚ - 1 ≠ 0 := by
    intro e'
    apply one_ne_zero (α := ℚ)
    simpa [coeff_exp, coeff_one] using congrArg (coeff 1) e'
  apply mul_left_cancel₀ ne
  linear_combination X * d + mean p * b -
    rescale (p.val : ℚ) (bernoulli'PowerSeries ℚ) * h - C ((p.val : ℚ)⁻¹) * e

private lemma mean_value (ht : 2 ≤ t) :
    ↑t * coeff t (logJet (t+1) (mean p)) = (-Split.pValue p false t) * p.val ^ t := by
  have : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [coeff_log _ _ (mean_ct p) (mean_diff p) le_rfl, map_sub, coeff_rescale,
    bernoulli'PowerSeries, coeff_mk, Algebra.algebraMap_self_apply, Split.pValue, Split.archValue,
    bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one]
  field_simp

end Bern

/-! ## Applications -/

/-- Exponential through degree t. -/
def expJet (t : ℕ) (x : R) : R :=
  ∑ i ∈ range (t+1), Ring.inverse (i.factorial : R) * x ^ i

lemma expJet_zero : expJet t (0 : R) = 1 := by
  simp [expJet, sum_range_succ', Ring.inverse_one]

lemma map_expJet (h : NatUnits R) (f : R →+* S) (x : R) :
    f (expJet t x) = expJet t (f x) := by
  simp [expJet, map_inverse_natCast h]

variable (j : ℚ →+* R) {x : R} (hx : x ^ (t+1) = 0)
include j hx

omit hx in
private lemma j_inv (n : ℕ) :
    j ((n : ℚ)⁻¹) = Ring.inverse (n : R) := by
  simpa [Ring.inverse_eq_inv'] using map_inverse_natCast (NatUnits.field ℚ) j n

private lemma nil_exp : nilEval j hx (exp ℚ) = expJet t x := by
  simp [nilEval_eq, coeff_exp, j_inv, expJet]

lemma log_expJet : logJet (t+1) (expJet t x) = x := by
  calc
    _ = nilEval j hx (logJet (t+1) (exp ℚ)) := by
      rw [map_logJet (natUnits ℚ), nil_exp]
    _ = nilEval j hx X := by
      rw [nilEval_eq, nilEval_eq]
      refine sum_congr rfl fun i hi => ?_
      rw [coeff_logexp (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := nilEval_X _ _

lemma expJet_pow (k : ℕ) : expJet t x ^ k = expJet t (k * x) := by
  rw [← nil_exp j hx, ← map_pow, exp_pow_eq_rescale_exp, nilEval_eq, expJet]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply, one_div, map_mul, map_pow,
    map_natCast, j_inv, mul_pow]
  ring

/-- Degree bound on an individual logarithm term. -/
lemma expand_term (z r : R) :
    ∃ c : ℕ → R, ∀ a : R,
      ∑ i ∈ range (t+1), a ^ i * c i =
        - logJet (t+1) ((1 - z * expJet t (a*x)) * r) := by
  let f := - logJet (t+1) ((1 - C z * PowerSeries.map j (exp ℚ)) * C r)
  refine ⟨fun i => coeff i f * x ^ i, fun a => ?_⟩
  have h : (a*x)^(t+1) = 0 := by rw [mul_pow, hx, mul_zero]
  have e : nilEval (.id R) h (PowerSeries.map j (exp ℚ)) = expJet t (a*x) := by
    rw [← nil_exp j h]
    simp [nilEval_eq, coeff_map]
  have u := ((NatUnits.field ℚ).map j).map (C : R →+* R⟦X⟧)
  trans nilEval (.id R) h f
  · rw [nilEval_eq]
    exact sum_congr rfl fun i _ => by rw [RingHom.id_apply, mul_pow]; ring
  · dsimp only [f]
    rw [map_neg, map_logJet u, map_mul, nilEval_C, map_sub, map_one, map_mul, nilEval_C, e]
    rfl

/-- Leading coefficient of the mean logarithm. -/
lemma expand_mean (p : Nat.Primes) (ht : 2 ≤ t) :
    ∃ c : ℕ → R, t * c t = j ((-Split.pValue p false t)) * (p.val * x)^t ∧
      ∀ a : R, ∑ i ∈ range (t+1), a ^ i * c i = logJet (t+1)
        (Ring.inverse (p.val : R) * ∑ i ∈ range p.val, expJet t (a*x) ^ i) := by
  refine ⟨fun i => j (coeff i (logJet (t+1) (mean p))) * x ^ i, ?_, fun a => ?_⟩
  · rw [← mul_assoc, ← map_natCast j, ← map_mul, mean_value p ht, map_mul, map_pow,
      map_natCast, mul_pow, mul_assoc]
  · have h : (a*x)^(t+1) = 0 := by rw [mul_pow, hx, mul_zero]
    trans nilEval j h (logJet (t+1) (mean p))
    · rw [nilEval_eq]
      exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    · rw [map_logJet (natUnits ℚ), mean, map_mul, nilEval_C, j_inv, map_sum]
      simp only [map_pow, nil_exp]

omit j hx

lemma coeff_ext (u : NatUnits R) (c d : ℕ → R)
    (h : ∀ a : ℕ, ∑ i ∈ range (t+1), (a:R)^i * c i = ∑ i ∈ range (t+1), (a:R)^i * d i)
    {i : ℕ} (hi : i ≤ t) : c i = d i := by
  have hu : IsUnit (Matrix.vandermonde fun k : Fin (t+1) => (k.val : R)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde_id_eq_superFactorial]
    have pos (n : ℕ) : 0 < n.superFactorial := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.superFactorial]
        positivity
    exact u _ (pos _).ne'
  have eq : (fun k : Fin (t+1) => c k.val) = (fun k : Fin (t+1) => d k.val) := by
    apply Matrix.mulVec_injective_of_isUnit hu
    funext k
    have e := h k.val
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at e
    exact e
  exact congrFun eq ⟨i, Nat.lt_succ_iff.mpr hi⟩


/-! ## Gaussian calculation

Write y = exp(X). Use the series g = Xy/(1+y²) (Euler
derivative of log(1−iy) is g(y−i)). Work over ℚ for g
itself.
-/


private def row (k : ℕ) : ℚ⟦X⟧ :=
  rescale 4 (PowerSeries.mk fun n =>
    Polynomial.aeval ((k:ℚ)/4) ((1 / n.factorial : ℚ) • Polynomial.bernoulli n))

private def g : ℚ⟦X⟧ :=
  C (1/4) * (row 3 - row 1)

private lemma row_eq (k : ℕ) :
    row k * (exp ℚ ^ 4 - 1) = 4 * X * exp ℚ ^ k := by
  have h := congrArg (rescale (4:ℚ)) (Polynomial.bernoulli_generating_function ((k:ℚ)/4))
  rw [map_mul, map_sub, map_one, map_mul, rescale_X, map_ofNat, rescale_rescale,
    div_mul_cancel₀ _ (by norm_num)] at h
  rw [row, exp_pow_eq_rescale_exp, exp_pow_eq_rescale_exp]
  simpa only [Nat.cast_ofNat] using h

private lemma twice_g :
    2 * coeff t g = Split.archValue true t * 4^t := by
  rw [Split.archValue, _root_.ite_eq_left rfl]
  simp [g, row, coeff_rescale]
  ring

private lemma g_eq : g * (1 + exp ℚ ^ 2) = X * exp ℚ := by
  have ne : 4 * (exp ℚ ^ 2 - 1) ≠ 0 := by
    intro h
    have h₁ := congrArg (coeff 1) h
    rw [exp_pow_eq_rescale_exp, ← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 4, coeff_C_mul, map_sub,
      coeff_rescale] at h₁
    norm_num [coeff_exp, coeff_one] at h₁
  have e : 4 * g = row 3 - row 1 := by
    rw [g, ← mul_assoc, ← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 4, ← map_mul]
    norm_num
  apply mul_left_cancel₀ ne
  linear_combination (exp ℚ ^ 4 - 1) * e + row_eq 3 - row_eq 1

variable {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1)

private def phase : K⟦X⟧ :=
  (1 - C i * exp K) * C ((1-i)⁻¹)

include hi

private lemma phase_coeff :
    t * coeff t (logJet (t+1) (phase i)) =
      coeff t (PowerSeries.map (algebraMap ℚ K) g * (exp K - C i)) := by
  have ne : 1 - i ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    norm_num at hi
  apply coeff_log _ _ (by simp [phase, ne]) _ le_rfl
  have h := congrArg (PowerSeries.map (algebraMap ℚ K)) g_eq
  simp only [_root_.map_mul, map_add, map_one, map_pow, map_X, map_exp] at h
  simp [phase, derivative_exp, Derivation.leibniz]
  have e : C i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  linear_combination C ((1-i)⁻¹) * C i * h -
    C ((1-i)⁻¹) * exp K * PowerSeries.map (algebraMap ℚ K) g * e

private def both (t : ℕ) : K⟦X⟧ :=
  C i * (logJet (t+1) (phase i) - logJet (t+1) (phase (-i)))

private lemma both_coeff :
    t * coeff t (both i t) = algebraMap ℚ K (Split.archValue true t * 4^t) := by
  rw [both, coeff_C_mul, map_sub, mul_left_comm, mul_sub, phase_coeff i hi,
    phase_coeff (-i) (by rw [neg_sq, hi])]
  simp only [mul_sub, map_sub, coeff_mul_C, coeff_map]
  rw [← twice_g, map_mul (algebraMap ℚ K), map_ofNat]
  linear_combination -2 * algebraMap ℚ K (coeff t g) * hi

include hx j

/-- Leading coefficient of the Gaussian combination. -/
lemma expand_both (f : K →+* R) :
    ∃ c : ℕ → R, t * c t = j (Split.archValue true t) * (4 * x)^t ∧
      ∀ a : R, ∑ k ∈ range (t+1), a ^ k * c k =
        f i * (logJet (t+1) ((1 - f i * expJet t (a*x)) * f ((1-i)⁻¹)) -
               logJet (t+1) ((1 - f (-i) * expJet t (a*x)) * f ((1 - -i)⁻¹))) := by
  obtain rfl : j = f.comp (algebraMap ℚ K) := Subsingleton.elim ..
  refine ⟨fun k => f (coeff k (both i t)) * x ^ k, ?_, fun a => ?_⟩
  · rw [← mul_assoc, ← map_natCast f, ← map_mul, both_coeff i hi,
      ← RingHom.comp_apply, map_mul, map_pow, map_ofNat, mul_pow, mul_assoc]
  · have h : (a*x)^(t+1) = 0 := by rw [mul_pow, hx, mul_zero]
    have e : nilEval f h (exp K) = expJet t (a*x) := by
      rw [← map_exp (algebraMap ℚ K), ← nil_exp (f.comp (algebraMap ℚ K)) h]
      simp only [nilEval_eq, coeff_map, RingHom.comp_apply]
    trans nilEval f h (both i t)
    · rw [nilEval_eq]
      exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
    · simp only [both, map_mul, map_sub, nilEval_C, map_logJet (natUnits K), phase, e, map_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
