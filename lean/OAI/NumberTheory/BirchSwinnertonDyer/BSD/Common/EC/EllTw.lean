module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Deletion.TwImpl

/-!
# Twists API
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Nat (Primes)
open Polynomial

theorem Twist.an {E T : EC ℚ} {d : ℕ} {χ : DirichletCharacter ℤ d}
    (h : E.Twist T χ) (n : ℕ) : T.an n = χ n * E.an n := by
  exact Deletion.twist_an h n

variable (E : EC ℚ) {q : Primes} {S : Finset Primes} {u v : Primes → ℂ}

theorem aeval_eulerPoly_ne_zero (q : Primes) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    aeval (x / (q.val:ℂ)) (E.eulerPoly q) ≠ 0 := by
  exact Deletion.aeval_eulerPoly_ne_zero E q hx

theorem twS_congr (h : ∀ q, q ∉ S → u q = v q) : E.twS S u = E.twS S v := by
  exact Deletion.twS_congr E h

theorem twS_insert (hq : q ∉ S) (hu : ‖u q‖ ≤ 1) :
    E.twS (insert q S) u =
      aeval (u q / (q.val:ℂ)) (E.eulerPoly q) * E.twS S u := by
  exact Deletion.twS_insert E hq hu

theorem twS_mono {T : Finset Primes} (h : S ⊆ T)
    (hu : ∀ q ∈ T \ S, ‖u q‖ ≤ 1) :
    E.twS T u =
      (∏ q ∈ T \ S, aeval (u q / (q.val:ℂ)) (E.eulerPoly q)) * E.twS S u := by
  exact Deletion.twS_mono E h hu

theorem TwSContinues.twS_eq {E : EC ℚ} {F : ℂ → ℂ}
    (h : E.TwSContinues S u F) : E.twS S u = F 1 := by
  exact Deletion.twS_eq E h

theorem euler_tw {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 3/2 < s.re) :
    ∃ x, HasSum (fun n : ℕ => χ n * E.an n / (n:ℂ)^s) x ∧
      HasProd (fun q : Primes => (aeval (χ q.val / (q.val:ℂ)^s) (E.eulerPoly q))⁻¹) x := by
  exact Deletion.euler_tw E χ hs

theorem twSContinues_of_dirichlet {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d)
    (hm : ∀ q : Primes, χ q.val = if q ∈ S then 0 else u q)
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F {s | 1 ≤ s.re})
    (hs : ∀ s : ℂ, 3/2 < s.re →
      HasSum (fun n : ℕ => χ n * E.an n / (n:ℂ)^s) (F s)) :
    E.TwSContinues S u F := by
  exact Deletion.of_dirichlet E χ hm F hF hs

theorem twS_eq {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d)
    (hm : ∀ q : Primes, χ q.val = if q ∈ S then 0 else u q)
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F {s | 1 ≤ s.re})
    (hs : ∀ s : ℂ, 3/2 < s.re →
      HasSum (fun n : ℕ => χ n * E.an n / (n:ℂ)^s) (F s)) :
    E.twS S u = F 1 :=
  (E.twSContinues_of_dirichlet χ hm F hF hs).twS_eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
