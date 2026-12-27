module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

/-!
# Weak modularity API
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common Filter
open scoped UpperHalfPlane

variable {E : EC ℚ} {S : Finset Nat.Primes} {a : ℕ → ℤ}

theorem MatchFactor.unique {q : Nat.Primes} {t t' : ℤ} (h : MatchFactor E q t)
    (h' : MatchFactor E q t') : t = t' := by
  exact h.inj h'

theorem MatchFactor.ne {q : Nat.Primes} {t : ℤ} (h : MatchFactor E q t) :
    t ≠ q.val + 1 := by
  exact h.not_eq

theorem Series.hecke_sum (h : Series E S a) {d : ℕ} (hd : 0 < d)
    (hS : ∀ q ∈ S, ¬q.val ∣ d) (n : ℕ) :
    a n * a d = ∑ e ∈ (n.gcd d).divisors, (e : ℤ) * a (n/e * (d/e)) := by
  exact h.hecke_sum' hd hS n

theorem eventually_match (E : EC ℚ) :
    ∀ᶠ q : Nat.Primes in cofinite, ∃ t, MatchFactor E q t := by
  exact E.degree_eventually.mono (fun _ h => ⟨_, E.euler_of_two h⟩)

theorem Series.unique (h : Series E S a) {b : ℕ → ℤ} (h' : Series E S b) :
    a = b := by
  exact h.unique' h'

theorem Series.bound (h : Series E S a) {t : ℝ} (ht : 1/2 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(a n : ℝ)| ≤ C * (n : ℝ)^t := by
  exact h.bound' ht

/-- Integer argument L-value, further deleting primes dividing D. -/
theorem Series.hasSum (h : Series E S a) {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D) :
    ∃ (z : ℝ) (c : ℚ), c ≠ 0 ∧ (z : ℂ) = E.L m ∧
      HasSum (fun n : ℕ => if n.Coprime D then a n / (n : ℝ)^m else 0) (c * z) := by
  exact h.hasSum' hm hD

/-- Weak modularity gives modular series deleted at any sufficiently large set. -/
theorem Weak.eventually_series (h : Weak E) :
    ∀ᶠ S : Finset Nat.Primes in atTop, ∃ a, Series E S a ∧ ModularSeries a := by
  exact h.eventually'

/-- A nonzero packet of coefficients suffices. -/
theorem weak_of_form {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} {u : ℕ → ℂ}
    (hf : IsCuspForm (CongruenceSubgroup.Gamma N) 2 f) (hu : QSeries 1 f u)
    (hne : ∃ n, u n ≠ 0)
    (hrec : ∀ᶠ q : Nat.Primes in cofinite, ∀ t, MatchFactor E q t →
      ∀ n, u (q.val * n) = t * u n -
        (if q.val ∣ n then q.val * u (n / q.val) else 0)) :
    Weak E := by
  exact HasForm.weak ⟨N,hN,f,hf,hu⟩ hne hrec (eventually_match E)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
