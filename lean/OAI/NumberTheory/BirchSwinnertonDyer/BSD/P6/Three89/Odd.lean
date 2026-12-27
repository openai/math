module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.LinearCombination


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]

open IsLocalRing

omit [CharZero R] in
private lemma even (h : Irreducible (2 : R)) {x : R} (hx : ¬ IsUnit x) :
    2 ∣ x := by
  rw [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq]
  exact hx

public lemma odd₀ (h : Irreducible (2 : R)) {x y : R}
    (he : y^2 = x^3 - 2*x^2 - 8*x - 2) : IsUnit x := by
  by_contra hx
  obtain ⟨u, rfl⟩ := even h hx
  obtain ⟨v, rfl⟩ := h.prime.dvd_of_dvd_pow (n := 2) (a := y)
    ⟨4*u^3 - 4*u^2 - 8*u - 1, by linear_combination he⟩
  apply h.not_isUnit
  refine isUnit_of_dvd_one ⟨2*u^3 - 2*u^2 - 4*u - v^2, ?_⟩
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  linear_combination he

/-- At the even abscissas, the value would have valuation three
or (when four divides x) be −1 modulo four after division by 16. -/
public lemma odd₁ (h : Irreducible (2 : R)) {x y : R}
    (he : y^2 = x^3 - 4*x^2 - 32*x - 16) : IsUnit x := by
  have take (a : R) (n : ℕ) (hd : 2 ∣ a^n) : 2 ∣ a := h.prime.dvd_of_dvd_pow hd
  by_contra hx
  obtain ⟨u,rfl⟩ := even h hx
  obtain ⟨v,rfl⟩ := take y 2 ⟨4*u^3 - 8*u^2 - 32*u - 8, by linear_combination he⟩
  obtain ⟨w,rfl⟩ := take v 2 ⟨u^3 - 2*u^2 - 8*u - 2, by
    apply mul_left_cancel₀ (show (4:R) ≠ 0 by norm_num)
    linear_combination he⟩
  obtain ⟨r,rfl⟩ := take u 3 ⟨w^2+u^2+4*u+1, by
    apply mul_left_cancel₀ (show (8:R) ≠ 0 by norm_num)
    linear_combination -he⟩
  let t := r^3-r^2-2*r
  have e : w^2 = 4*t-1 := by
    apply mul_left_cancel₀ (show (16:R) ≠ 0 by norm_num)
    dsimp only [t]; linear_combination he

  obtain ⟨z,hz⟩ := take (w-1) 2 ⟨2*t-w, by linear_combination e⟩
  rw [sub_eq_iff_eq_add.mp hz] at e
  apply h.not_isUnit
  refine isUnit_of_dvd_one ⟨t-z^2-z,?_⟩
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  linear_combination e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
