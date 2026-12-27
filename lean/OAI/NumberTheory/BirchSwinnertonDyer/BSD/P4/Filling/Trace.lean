module
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The column approximation recipe, integrally

Approximation to a crystalline column at a high cutoff.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling

variable {T : Type*} [AddCommGroup T]

/--
Write q for the cutoff index and k for p^(q+1)−1.

* T: integral scalar columns.
* z n: multiplication by z^n.
* tau : transition from cutoff 0 to q.
* hit N P x : at q, x/p^P plus étale unit section agrees with the
  target crystalline column to horizon N.
* jet P x : at q, x/p^P represents **minus** the target period
  value in the de Rham fiber on specified legs.

Recipe at any depth h:
* y/p^d at low cutoff.
* jet correction z^h b/p^d at high cutoff.
* partial sums v_m/p^(d+m) for a scaled series in z^k/p at low cutoff,
  expressed in high coordinates.
The first, minus the second, minus z^h times the third, hits the
target through horizon m.
-/
def Trace (p : Nat.Primes) (z : ℕ → T →+ T) (k : ℕ)
    (tau : T → T) (hit : ℕ → ℕ → T → Prop) (jet : ℕ → T → Prop) : Prop :=
  ∀ h : ℕ, ∃ (d : ℕ) (y b : T) (v : ℕ → T),
    jet d (z h b) ∧ v 0 = 0 ∧
    (∀ m, ∃ a, v (m+1) = p.val • (v m + z (k*m) (tau a))) ∧
    ∀ N m, N ≤ m →
      hit N (d+m) (p.val^m • tau y - (p.val^m • z h b + z h (v m)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling
