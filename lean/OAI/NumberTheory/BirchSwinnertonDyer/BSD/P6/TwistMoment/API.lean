module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom.Peel

/-!
# Quadratic large sieve
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

/-- Heath-Brown, in bilinear form, using positive integers in both variables
and allowing even (squarefree) numbers upstairs. Size parameters logarithmic. -/
lemma quadratic_sieve {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ {M N : ℝ},
    0 ≤ M → 0 ≤ N →
    ∀ (I J : Finset ℕ+) (a b : ℕ+ → ℂ) {A B : ℝ},
    (∀ m ∈ I, Odd m.val ∧ Squarefree m.val ∧ ht m ≤ M) →
    (∀ n ∈ J, Squarefree n.val ∧ ht n ≤ N) →
    ∑ m ∈ I, ‖a m‖^2 ≤ Real.exp (2*A) →
    ∑ n ∈ J, ‖b n‖^2 ≤ Real.exp (2*B) →
    Tab (∑ m ∈ I, ∑ n ∈ J, a m * b n * chi m n) (A+B+C+(1/2+ε)*max M N) := by
  exact Loom.bill he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
