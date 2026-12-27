module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Wild.Wild

/-!
# Elliptic coefficients, API

Before modularity; for the natural-number conductor and its
compatibility with modularity see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Nat (Primes)
open Filter Polynomial MeasureTheory

variable (E : EC ℚ) (q : Primes)

theorem degree_le : E.degree q ≤ 2 := by
  exact Factors.degree_le E q

theorem degree_eventually : ∀ᶠ q in cofinite, E.degree q = 2 := by
  exact Factors.degree_eventually E

/-- Degree via any auxiliary Tate prime. -/
theorem degree_eq_finrank {p q : Primes} (hp : p ≠ q) :
    E.degree q = Module.finrank ℚ_[p] (inertiaSpace (E.ρV p) (ratPlace q).inertia) := by
  exact Factors.degree_eq_finrank E hp

theorem ap_of_zero {q : Primes} (h : E.degree q = 0) : E.ap q = 0 := by
  exact Factors.ap_of_zero E h

theorem ap_of_one {q : Primes} (h : E.degree q = 1) :
    E.ap q = 1 ∨ E.ap q = -1 := by
  exact Factors.ap_of_one E h

theorem ap_sq_lt : E.ap q ^ 2 < (4:ℤ) * q.val := by
  exact Factors.ap_sq_lt E q

theorem euler_of_zero {q : Primes} (h : E.degree q = 0) :
    E.euler (ratPlace q) = 1 := by
  exact Factors.euler_of_zero E h

theorem euler_of_one {q : Primes} (h : E.degree q = 1) :
    E.euler (ratPlace q) = X - C (E.ap q / (q.val:ℂ)) := by
  exact Factors.euler_of_one E h

theorem euler_of_two {q : Primes} (h : E.degree q = 2) :
    E.euler (ratPlace q) = X^2 - C (E.ap q / (q.val:ℂ)) * X + C ((q.val:ℂ)⁻¹) := by
  exact Factors.euler_of_two E h

theorem map_eulerPoly :
    (E.eulerPoly q).map (algebraMap ℤ ℂ) =
    (E.euler (ratPlace q)).reverse.comp (C (q.val:ℂ) * X) := by
  exact Factors.map_eulerPoly E q

theorem D_eq (s : ℂ) :
    E.euler.D (ratPlace q) (s - 1) = aeval ((q.val:ℂ) ^ (-s)) (E.eulerPoly q) := by
  exact Factors.D_eq E q s

@[simp] theorem an_zero : E.an 0 = 0 := by
  exact (Factors.law E).zero

@[simp] theorem an_one : E.an 1 = 1 := by
  exact (Factors.law E).one

theorem an_prime : E.an q = E.ap q := by
  exact (Factors.law E).prime q

theorem an_mul (n : ℕ) :
    E.an (q.val * n) = E.ap q * E.an n -
      (if q.val ∣ n then E.detCoeff q * E.an (n / q.val) else 0) := by
  exact (Factors.law E).recu q n

theorem an_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    E.an (m * n) = E.an m * E.an n := by
  exact (Factors.law E).coprime (Factors.pair E) h

theorem an_bound {t : ℝ} (ht : 1/2 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(E.an n : ℝ)| ≤ C * (n : ℝ)^t := by
  exact (Factors.law E).bound (Factors.pair E) ht

theorem hasSum_an {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun n : ℕ => E.an n / (n:ℂ)^s) (E.L s) := by
  exact Factors.hasSum_an E hs

-- Keep the original depth domain as API
theorem codim_eq {p q : Primes} (hp : p ≠ q) {r : ℝ} :
    (hr : -1 < r) → E.codim q r = 2 - Module.finrank ℚ_[p]
      (inertiaSpace (E.ρV p) ((ratPlace q).absUpper r)) :=
  fun _ => Wild.codim_eq E hp r

theorem codim_nonneg (r : ℝ) : 0 ≤ E.codim q r := by
  exact Wild.codim_nonneg E q r

theorem codim_integrableOn (a : ℝ) : IntegrableOn (E.codim q) (Set.Ioi a) := by
  exact Wild.codim_integrableOn E q a

theorem conductorExp_nonneg : 0 ≤ E.conductorExp q :=
  setIntegral_nonneg measurableSet_Ioi (fun r _ => E.codim_nonneg q r)

theorem swan_nonneg : 0 ≤ E.swan q :=
  setIntegral_nonneg measurableSet_Ioi (fun r _ => E.codim_nonneg q r)

theorem conductorExp_eq : E.conductorExp q = 2 - E.degree q + E.swan q := by
  exact Wild.conductorExp_eq E q

theorem swan_eq_zero {q : Primes} (h : E.degree q ≠ 0) : E.swan q = 0 := by
  exact Wild.swan_eq_zero E h

theorem degree_two_iff : E.degree q = 2 ↔ E.conductorExp q = 0 := by
  rw [conductorExp_eq]
  constructor
  · intro h; rw [swan_eq_zero _ (by omega), h]; norm_num
  · intro h
    have : (2 : ℝ) ≤ E.degree q := by linarith [E.swan_nonneg q]
    exact le_antisymm (E.degree_le q) (by exact_mod_cast this)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
