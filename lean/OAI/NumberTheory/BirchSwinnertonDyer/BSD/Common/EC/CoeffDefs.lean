module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal

/-!
# Elliptic coefficients and conductor

Canonical data for a rational elliptic curve, built from the Euler factors
and Galois realization (before any modularity). In particular integers
`ap` (indexed by primes) and `an` (indexed by naturals), and a natural
number `conductor`.

Some of the definitions use harmless totalizations (floor to cast to ℤ;
classical choice even with fallback). For the conductor, to cleanly state
the *intended* property including existence and integrality, we give the
predicate `HasConductor`. It doesn't use floor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Nat (Primes)

variable (E : EC ℚ)

/-- Degree of the Euler polynomial. -/
def degree (q : Primes) : ℕ :=
  (E.euler (ratPlace q)).natDegree

/-- Prime coefficient, also at bad primes. Equivalently `q + δ − #`, where
`δ` indicates degree two and `#` is the point count on the neutral component
of the special fiber of a Néron model. -/
def ap (q : Primes) : ℤ :=
  q.val + (if E.degree q = 2 then 1 else 0)
    - ⌊q.val * ((E.euler (ratPlace q)).eval 1).re⌋

/-- Degree-two coefficient. -/
def detCoeff (q : Primes) : ℤ :=
  if E.degree q = 2 then q.val else 0

open Polynomial in
/-- Euler polynomial in classical orientation over the integers.
For this orientation, the local L-function is the reciprocal
of the evaluation at q^(-s). -/
def eulerPoly (q : Primes) : Polynomial ℤ :=
  1 - C (E.ap q) * X + C (E.detCoeff q) * X^2

/-- Coefficients of the Euler product.
Zero at zero, for q-series applications. -/
def an : ℕ → ℤ :=
  Classical.epsilon fun a =>
    a 0 = 0 ∧ a 1 = 1 ∧ ∀ (q : Primes) (n : ℕ),
      a (q.val * n) = E.ap q * a n -
        (if E.degree q = 2 ∧ q.val ∣ n then q.val * a (n / q.val) else 0)

/-- Codimension of upper ramification invariants, via an auxiliary
Tate prime (here explicit). Use for `p ≠ q`. -/
def codimAux (p q : Primes) (r : ℝ) : ℝ :=
  2 - Module.finrank ℚ_[p]
    (inertiaSpace (E.ρV p) ((ratPlace q).absUpper r))

/-- Codimension of upper ramification invariants. -/
def codim (q : Primes) : ℝ → ℝ :=
  E.codimAux (auxPrime (ratPlace q)) q

/-- Conductor exponent, defined a priori as real via the upper numbering. -/
def conductorExp (q : Primes) : ℝ :=
  ∫ r in Set.Ioi (-1 : ℝ), E.codim q r

/-- Swan exponent. -/
def swan (q : Primes) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), E.codim q r

/-- Positive integer conductor, matching the ramification formula. -/
structure HasConductor (N : ℕ) : Prop where
  pos : 0 < N
  factorization (q : Primes) : (N.factorization q : ℝ) = E.conductorExp q

/-- The conductor. Uses choice, with fallback to 1 for totalization. -/
def conductor : ℕ :=
  open scoped Classical in
    if h : ∃ N, E.HasConductor N then h.choose else 1

lemma conductor_pos : 0 < E.conductor := by
  unfold conductor
  split
  · rename_i h; exact h.choose_spec.pos
  · decide

variable {E} {M N : ℕ}

lemma HasConductor.unique (h : E.HasConductor M) (h' : E.HasConductor N) : M = N := by
  apply Nat.eq_of_factorization_eq h.pos.ne' h'.pos.ne'
  intro q
  by_cases hq : q.Prime
  · exact_mod_cast (h.factorization ⟨q,hq⟩).trans (h'.factorization _).symm
  simp [Nat.factorization_eq_zero_of_not_prime _ hq]

lemma HasConductor.eq (h : E.HasConductor N) : N = E.conductor := by
  apply h.unique
  have ex : ∃ M, E.HasConductor M := ⟨_, h⟩
  rw [conductor, _root_.dite_eq_left ex]
  exact ex.choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
