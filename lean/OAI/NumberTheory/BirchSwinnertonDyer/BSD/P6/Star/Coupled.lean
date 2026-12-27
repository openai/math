module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction

/-!
# The algebraic part of the calibrating pair

Geometric isogeny and ranks, before any calibration.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

namespace Star

theorem coupled_five : Interpolation.Coupled (E 1) (E 5) := by
  exact .of_twin (twin 5) rank_one rank_five

theorem coupled_seven : Interpolation.Coupled (E 1) (E 7) := by
  exact .of_twin (twin 7) rank_one rank_seven

private theorem goodAux (d : ℕ) [NeZero d] (p : Nat.Primes) (h : ¬ p.val ∣ 2*d) :
    (E d).GoodAt (ratPlace p) := by
  exact goodAt d p h

theorem pair_good (p : Nat.Primes) (hp : 5 < p.val) :
    (E 1).GoodAt (ratPlace p) ∧ (E 5).GoodAt (ratPlace p) := by
  refine ⟨goodAux _ _ ?_, goodAux _ _ ?_⟩
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · rw [p.property.dvd_mul, not_or]
    exact ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega), Nat.not_dvd_of_pos_of_lt (by decide) hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
