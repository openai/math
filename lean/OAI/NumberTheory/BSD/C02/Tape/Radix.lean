module
public import OAI.NumberTheory.BSD.C02.Tape.Write
public import OAI.NumberTheory.BSD.C02.Model.Round
public import OAI.NumberTheory.BSD.LogPrime

/-!
# Radices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter

namespace Modulus

/-- Prime-power modulus with specified width, rounded additively. -/
def radix (p : Nat.Primes) (t : ℝ) : Modulus where
  val n := p.val ^ hrnd (t / logp p) n
  pos _ := pow_pos p.property.pos _
  w := max t 0
  tendsto := by
    have h := (tendsto_hrnd (t / logp p)).mul_const (logp p)
    rw [max_mul_of_nonneg _ _ (logp_pos p).le, div_mul_cancel₀ _ (logp_pos p).ne',
      zero_mul] at h
    refine h.congr (fun n => ?_)
    rw [Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div]
    rfl

lemma radix_val (p : Nat.Primes) (t : ℝ) (n : ℕ+) :
    (radix p t).val n = p.val ^ hrnd (t / logp p) n := rfl

@[simp] lemma radix_w (p : Nat.Primes) (t : ℝ) :
    (radix p t).w = max t 0 := rfl

lemma radix_add (p : Nat.Primes) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∀ᶠ n in divF, (radix p (t+u)).val n = (radix p t).val n * (radix p u).val n := by
  filter_upwards [hrnd_add (div_nonneg ht (logp_pos p).le)
      (div_nonneg hu (logp_pos p).le)] with n hn
  rw [radix_val, add_div, hn, pow_add]
  rfl

end Modulus


namespace Tbl

variable {s : Scale} (X : Coord s) (R : Type) [Semiring R] (p : Nat.Primes)

/-- Radix matrix, as a scalar. -/
def radix (t : ℝ) : Tbl X X R :=
  scalar X fun n => (Modulus.radix p t).val n

lemma radix_apply (t : ℝ) (n : ℕ+) [DecidableEq (X n)] :
    radix X R p t n =
      Matrix.diagonal (fun _ => ((Modulus.radix p t).val n : R)) := scalar_apply _ _

lemma radix_nonpos {t : ℝ} (ht : t ≤ 0) :
    radix X R p t = ident X R := by
  classical
  funext n
  simp [radix_apply, Modulus.radix_val,
    hrnd_nonpos (div_nonpos_of_nonpos_of_nonneg ht (logp_pos p).le)]

@[simp] lemma radix_zero : radix X R p 0 = ident X R :=
  radix_nonpos X R p le_rfl

lemma radix_add {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∀ᶠ n in divF, radix X R p (t+u) n =
      ((radix X R p t).mul (radix X R p u)) n := by
  classical
  filter_upwards [Modulus.radix_add p ht hu] with n hn
  simp [radix_apply, hn]

variable {X R}
lemma radix_mul {Y : Coord s} (a : Tbl X Y R) (p : Nat.Primes) (t : ℝ) :
    (radix X R p t).mul a = a.mul (radix Y R p t) := by
  classical
  ext n i j
  simp [radix_apply, Nat.cast_comm]

end Tbl

end OAI.NumberTheory.BSD.C02
