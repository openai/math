module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The total Chern recurrence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild.Newton

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {f g : R⟦X⟧}

def sequence (s : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => (n+1 : ℚ)⁻¹ • ∑ i ∈ (Finset.antidiagonal n).attach,
      s i.val.1 * sequence s i.val.2
termination_by n => n
decreasing_by
  have := Finset.mem_antidiagonal.mp i.property
  omega

def solve (f : R⟦X⟧) : R⟦X⟧ := mk (sequence (fun n => coeff n f))

lemma coeff_zero (f : R⟦X⟧) : coeff 0 (solve f) = 1 := by
  rw [solve,coeff_mk, sequence]

lemma coeff_succ (f : R⟦X⟧) (n) :
    coeff (n+1) (solve f) = (n+1 : ℚ)⁻¹ • coeff n (f * solve f) := by
  rw [solve, coeff_mk,sequence,coeff_mul]
  simp only [coeff_mk]
  rw [← Finset.sum_attach (Finset.antidiagonal n)]

lemma deriv (f : R⟦X⟧) : derivative (solve f) = f * solve f := by
  ext n
  rw [coeff_derivative,coeff_succ,mul_comm,
    ← show algebraMap ℚ R (n+1) = n+1 by simp, ← Algebra.smul_def]
  exact smul_inv_smul₀ (by positivity) _

lemma of_deriv (h : derivative g = f * g) (hc : coeff 0 g = 1) : solve f = g := by
  ext n
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => rw [coeff_zero,hc]
  | succ n =>
    have e : coeff n (f * solve f) = coeff n (f * g) := by
      rw [coeff_mul,coeff_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_antidiagonal.mp hi
      rw [ih i.2 (by omega)]
    rw [coeff_succ,e, ← h, coeff_derivative,mul_comm,
      ← show algebraMap ℚ R (n+1) = n+1 by simp, ← Algebra.smul_def]
    exact inv_smul_smul₀ (by positivity) _

lemma solve_add (f g : R⟦X⟧) : solve (f + g) = solve f * solve g := by
  apply of_deriv
  · rw [Derivation.leibniz,deriv,deriv,smul_eq_mul,smul_eq_mul]; ring
  rw [coeff_zero_eq_constantCoeff,map_mul,← coeff_zero_eq_constantCoeff,coeff_zero,coeff_zero,one_mul]

omit [Algebra ℚ R] in
private lemma deriv_rescale (f : R⟦X⟧) (p : R) :
    derivative (rescale p f) = C p * rescale p (derivative f) := by
  ext n
  rw [coeff_derivative,coeff_rescale,pow_succ,coeff_C_mul,coeff_rescale,coeff_derivative]
  ring

private lemma vanishes {p : ℕ} (hp : 1 < p) (h : rescale (p : R) g = f * g)
    (hc : coeff 0 g = 0) (hf : coeff 0 f = 1) : g = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with | h n ih =>
  by_cases hn : n = 0
  · exact hn.symm ▸ hc
  have e := congrArg (coeff n) h
  rw [coeff_rescale, coeff_mul,
    Finset.sum_eq_single_of_mem (0,n) (by simp)] at e
  · have u : IsUnit ((p:R)^n - 1) := by
      have : 1 < (p:ℚ)^n := one_lt_pow₀ (by exact_mod_cast hp) hn
      simpa only [map_sub,map_pow,map_natCast,map_one] using
        (isUnit_iff_ne_zero.mpr (sub_pos.mpr this).ne').map (algebraMap ℚ R)
    dsimp at e
    apply u.mul_right_inj.mp
    rw [sub_mul,one_mul,e,hf,one_mul,sub_self,mul_zero]
  · rintro ⟨i,j⟩ hj ne
    have : j < n := by
      have := Finset.mem_antidiagonal.mp hj
      simp only [ne_eq,Prod.mk.injEq] at ne
      omega
    dsimp
    rw [ih j this,mul_zero]

lemma deriv_adams {p : ℕ} (hp : 1 < p) (h : rescale (p : R) f = f^p)
    (hf : coeff 0 f = 1) :
    derivative f = C (coeff 1 f) * f := by
  have d := deriv_rescale f (p : R)
  rw [h,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,map_natCast] at d
  have u : IsUnit (p : R⟦X⟧) := by
    have q : IsUnit (p : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
    simpa using (q.map (algebraMap ℚ R)).map C
  rw [u.mul_right_inj] at d
  apply sub_eq_zero.mp
  apply vanishes (f := f^(p-1)) hp
  · rw [map_sub,map_mul,h,← d,show rescale (p : R) (C (coeff 1 f)) =
      C (coeff 1 f) by
        ext n; cases n <;> simp [coeff_rescale], mul_sub]
    have v : f^p = f^(p-1) * f := by rw [← pow_succ,Nat.sub_add_cancel hp.le]
    rw [v]
    ring
  · rw [map_sub,coeff_derivative,coeff_C_mul,hf]; simp
  · rw [coeff_zero_eq_constantCoeff,map_pow,← coeff_zero_eq_constantCoeff,hf,one_pow]

def sign : ℕ → ℚ
  | 0 => 1
  | n+1 => sign n * (-(n + 2))

def slope (f : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => sign n • coeff (n+1) f

def total (f : R⟦X⟧) : R⟦X⟧ :=
  solve (slope f)

lemma total_zero : total (0 : R⟦X⟧) = 1 := by
  apply of_deriv
  · rw [mul_one,Derivation.map_one_eq_zero]
    ext n
    simp [slope]
  · simp

lemma total_add (f g : R⟦X⟧) : total (f + g) = total f * total g := by
  have e : slope (f + g) = slope f + slope g := by ext n; simp [slope]
  rw [total,e,solve_add]
  rfl

lemma total_coeff_zero (f : R⟦X⟧) : coeff 0 (total f) = 1 := coeff_zero _

lemma total_coeff_succ (f : R⟦X⟧) (n : ℕ) :
    coeff (n+1) (total f) = (n+1 : ℚ)⁻¹ •
      ∑ i ∈ Finset.antidiagonal n,
        (sign i.1 • coeff (i.1+1) f) * coeff i.2 (total f) := by
  simp only [total,coeff_succ,coeff_mul,slope,coeff_mk]

lemma total_coeff_one (f : R⟦X⟧) : coeff 1 (total f) = coeff 1 f := by
  simpa [sign,total_coeff_zero] using total_coeff_succ f 0

variable {S : Type*} [CommRing S] [Algebra ℚ S]

lemma total_map (ψ : R →ₐ[ℚ] S) {g : S⟦X⟧} (e : ∀ n, coeff n g = ψ (coeff n f)) (n) :
    coeff n (total g) = ψ (coeff n (total f)) := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => rw [total_coeff_zero,total_coeff_zero,map_one]
  | succ n =>
    rw [total_coeff_succ,total_coeff_succ,map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_antidiagonal.mp hi
    rw [e,ih i.2 (by omega),map_mul,map_smul]

lemma total_adams {p : ℕ} (hp : 1 < p) (h : rescale (p : R) f = f^p)
    (hf : coeff 0 f = 1) :
    total f = 1 + C (coeff 1 f) * X := by
  apply of_deriv
  · rw [map_add,Derivation.map_one_eq_zero,Derivation.leibniz,derivative_C,derivative_X,
      smul_zero,smul_eq_mul,mul_one,add_zero,zero_add,mul_add,mul_one,← mul_assoc]
    ext n
    rw [map_add]
    cases n with
    | zero => simp [slope,sign]
    | succ n =>
      have e := congrArg (coeff (n+1)) (deriv_adams hp h hf)
      rw [coeff_derivative,coeff_C_mul] at e
      rw [coeff_succ_C,coeff_succ_mul_X,coeff_mul_C]
      simp only [slope,coeff_mk,sign,Algebra.smul_def,map_mul,map_neg,map_add,map_natCast,map_ofNat]
      push_cast at e
      linear_combination algebraMap ℚ R (sign n) * e
  · simp

lemma total_adams_above {p : ℕ} (hp : 1 < p) (h : rescale (p : R) f = f^p)
    (hf : coeff 0 f = 1) {n : ℕ} (hn : 1 < n) :
    coeff n (total f) = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [total_adams hp h hf,map_add,coeff_one,coeff_succ_mul_X,coeff_succ_C]
  simp

end ChowBuild.Newton
end OAI.NumberTheory.Langlands.AG
