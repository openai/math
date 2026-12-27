module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Couple

The period (volume) of the split and regulator columns.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed
open scoped Real _root_.Matrix

variable (E : EC ℚ)

def scope : Fin 2 ≃ E.cofShape := (Fintype.equivFinOfCardEq E.card_shape).symm

lemma scope_norm : ‖(E.luff (E.scope 0) (E.scope 1) : ℂ)‖ = 1 := by
  have h := congrArg (fun M => M (E.scope 0) (E.scope 0)) E.luff_mul_self
  simp only [Matrix.mul_apply, ← E.scope.sum_comp, Fin.sum_univ_two] at h
  simp [luff_diag_entry, luff_reverse_entry E (E.scope 0) (E.scope 1)] at h
  have u : IsUnit (E.luff (E.scope 0) (E.scope 1)) :=
    isUnit_iff_dvd_one.mpr ⟨_, h.symm⟩
  rcases Int.isUnit_iff.mp u with e|e <;> simp [e]

variable (y : E.cofShape → ℤ) (n : ℕ)

def beat := Symbol.loop (E.cof.shift n) (fun i => (y i : ℚ))

lemma beat_z (p : Primes) :
    (E.beat y n).z p = post ((E.cof.shift n).actQ p) (fun i => (y i : ℚ_[p])) := by
  funext g
  simp [beat, Symbol.z_loop, post, act_eq]

def couple (x : Symbol (E.cof.shift n)) : (ell E).coeff.ι → Symbol ((ell E).obj n) :=
  ![E.beat y n, x] ∘ E.scope.symm

lemma couple_scope (x : Symbol (E.cof.shift n)) (i : Fin 2) :
    E.couple y n x (E.scope i) = ![E.beat y n, x] i := by simp [couple]

lemma couple_period (x : Symbol (E.cof.shift n)) :
    (ell E).period n (E.couple y n x) =
      ‖E.brace (fun i => (y i : ℂ)) x.arch‖ * (2*π) ^ (2*n+1) := by
  rw [period, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  congr 1
  erw [brace_formula _ _ _ E.scope, norm_mul, scope_norm, one_mul,
    ← Matrix.det_submatrix_equiv_self E.scope, Matrix.det_fin_two]
  simp [archMatrix, couple_scope, beat, Symbol.arch_loop, mul_comm]

variable {E y n}

variable {S : Finset Primes} {x : Symbol (E.cof.shift n)}

lemma Signed.couple_ne_of_ne (hx : E.Signed y n S x) (hn : 0 < n)
    (hd : E.dues S (-(n:ℤ)) ≠ 0) :
    (ell E).period n (E.couple y n x) ≠ 0 := by
  simp [couple_period, hx.ne hn hd, Real.pi_ne_zero]

lemma Signed.couple_ne (hx : E.Signed y n S x) (hn : 2 ≤ n) :
    (ell E).period n (E.couple y n x) ≠ 0 :=
  hx.couple_ne_of_ne (by omega) (E.dues_ne _ (by omega))

def premium (E : EC ℚ) (S : Finset Primes) (n : ℕ) : ℚ :=
  E.dues S n / (E.dues S (-(n:ℤ)) * (E.conductor : ℚ)^n * (n-1).factorial * n.factorial)

lemma Signed.arch_ratio (hx : E.Signed y n S x) (hn : 2 ≤ n) :
    ‖((ell E).euler.without S).L n‖ =
      (ell E).period n (E.couple y n x) * (↑|E.premium S n| : ℝ) := by
  have hn' : (ell E).exponent + 1 < (n : ℂ).re := by
    simp [exponent]
    linarith [show 2 ≤ (n:ℝ) by exact_mod_cast hn]
  have d : ((ell E).euler.without S).L n = E.dues S n * E.euler.L n := by
    rw [(ell E).good.L_without hn', dues_cast, Int.cast_natCast]
    rfl
  rw [d, norm_mul, Complex.norm_ratCast, couple_period, calibrated_dues.mp hx.calibrated, premium]
  have hc := E.conductor_pos
  have hd := E.dues_ne S (show -(n:ℤ) ≠ -1 by omega)
  push_cast
  simp only [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
