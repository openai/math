module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Hints

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Check
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.CasselsElliptic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five

open Interpolation

/-- Keep just much weaker inputs from a full calibration (modulus). -/
theorem weaken : Goal A → Hints := by
    intro h
    have coeff := h.2.trans B_formula
    have nz : 0 < Nat.card A.Sha := Nat.pos_of_ne_zero fun e =>
      norm_ne_zero_iff.mpr A.leadingCoeff_ne (by simpa [e] using coeff)
    have den : A.period * A.regulator ≠ 0 := fun e =>
      norm_ne_zero_iff.mpr A.leadingCoeff_ne (by rw [coeff,e]; simp)
    have := (Nat.card_pos_iff.mp nz).2
    have r : ratio = (Nat.card A.Sha : ℝ) := by
      rw [ratio, ← leading (h.1.trans Star.rank_five),
        div_eq_iff den, coeff]
      ring
    constructor
    · obtain ⟨k,e⟩ := Common.AV.square_sha_of_dim_one A.dim_eq_one
      refine ⟨k,?_,by simp [r,e,sq]⟩
      rw [← Nat.not_even_iff_odd]
      intro even
      have d : 2 ∣ Nat.card A.Sha := by rw [e]; exact dvd_mul_of_dvd_left even.two_dvd _
      obtain ⟨c,ord⟩ := exists_prime_addOrderOf_dvd_card' 2 d
      have : 2 • c = 0 := by simpa [ord] using addOrderOf_nsmul_eq_zero c
      simp [Star.sha_five_two c this] at ord
    · exact fun _ => ⟨‹_›, fun _ e _ _ _ => by rw [← Nat.cast_injective (r.symm.trans e)]⟩

/-- The detailed checks at the bad primes, with 5-descent.
This also gives the specific value of the Sha factor. -/
theorem Hints.checked : Hints → Goal A ∧ Nat.card A.Sha = 1 := by
  exact Five.checked

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five
