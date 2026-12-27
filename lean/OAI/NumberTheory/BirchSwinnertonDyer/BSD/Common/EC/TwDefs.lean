module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Elliptic coefficient twists

`Twist` compares two curves via a quadratic Dirichlet character.
`twS` is a complex value defined via Euler continuation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Nat (Primes)
open Polynomial

/-- Twist, in coefficient space (no geometric data here). -/
def Twist (E T : EC ℚ) {d : ℕ} (χ : DirichletCharacter ℤ d) : Prop :=
  (∀ q : Primes, T.ap q = χ q.val * E.ap q) ∧
  (∀ q : Primes, T.degree q = if χ q.val = 0 then 0 else E.degree q)

/-- Continuation of the imprimitive twisted L-function to `Re ≥ 1`. -/
structure TwSContinues (E : EC ℚ) (S : Finset Primes) (u : Primes → ℂ)
    (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F {s | 1 ≤ s.re}
  euler : ∀ s : ℂ, 3/2 < s.re →
    HasProd (fun q => if q ∈ S then 1 else
      (aeval (u q / (q.val:ℂ)^s) (E.eulerPoly q))⁻¹) (F s)

open scoped Classical in
/-- Twisted value at one, via Euler continuation. Fallback 0 if nonexistent. -/
def twS (E : EC ℚ) (S : Finset Primes) (u : Primes → ℂ) : ℂ :=
  if h : ∃ F, E.TwSContinues S u F then h.choose 1 else 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
