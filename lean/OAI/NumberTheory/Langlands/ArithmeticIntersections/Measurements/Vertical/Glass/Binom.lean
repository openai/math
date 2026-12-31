module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Extract

/-!
Endpoint translation binomials and coefficient rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

def binom {R : Type*} [Semiring R] (a b : ℕ) (z : R) := z ^ (a-b) * a.choose b

theorem binom_zero {R : Type*} [Semiring R] {a b : ℕ} (h : a < b) (z : R) :
    binom a b z = 0 := by simp [binom, Nat.choose_eq_zero_of_lt h]

theorem binom_sum {R : Type*} [CommSemiring R] (x z : R) {a n : ℕ} (h : a ≤ n) :
    (x + z)^a = ∑ b ∈ Finset.range (n+1), x^b * binom a b z := by
  rw [← Finset.sum_subset (s₁ := Finset.range (a+1))
    (Finset.range_mono (Nat.succ_le_succ h))]
  · simp only [add_pow, binom, mul_assoc]
  · intro b _ hb
    simp only [Finset.mem_range, not_lt] at hb
    rw [binom_zero hb,mul_zero]

abbrev Free (o : Var) (Q : Poly p Var) := Uses Q {x | x ≠ o}

variable {o : Var} {P Z : Poly p Var}

theorem free_degree (h : Free o P) : degreeOf o P ≤ 0 := by
  rw [degreeOf_le_iff]
  intro m hm
  exact le_of_eq ((on_iff.mp (h.support hm)) o (by simp))

theorem free_fix (h : Free o P) (Z) : shearPoly o Z P = P := by
  refine h.fixed ?_
  intro x (hx : x ≠ o)
  simp [shearPoly,hx]

theorem shear_inv (h : Free o Z) (P) :
    shearPoly o (-Z) (shearPoly o Z P) = P := by
  apply Uses.fixed (f := (shearPoly o (-Z)).comp (shearPoly o Z)) uses_univ
  intro x _
  by_cases hx : x = o
  · subst x
    simp only [AlgHom.comp_apply, show shearPoly o Z (X o) = X o + Z by simp [shearPoly],
      map_add, free_fix h]
    simp [shearPoly]
  · simp [shearPoly,hx]

theorem free_binom (h : Free o Z) (a b) : Free o (binom a b Z) := by
  refine (h.pow _).mul ?_
  simpa using (uses_C (S := {x | x ≠ o}) (↑(a.choose b) : QpBar p))

private theorem slice (h : Free o P) (i : Ix) (a b : ℕ) :
    (P * X o ^ a).coeff (i.erase o + Finsupp.single o b) =
      if b = a then P.coeff (i.erase o) else 0 := by
  have h2 : Uses (X o ^ a : Poly p Var) {o} := Uses.pow (by simp) _
  rw [h.coeff_mul h2 (by simp) (by simp [on_iff]) (by
    simp [on_iff,Finsupp.single_apply]; aesop)]
  have e : Finsupp.single o a = Finsupp.single o b ↔ b = a :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h.symm o,fun h ↦ by rw [h]⟩
  rw [X_pow_eq_monomial,coeff_monomial, if_congr e rfl rfl, mul_ite,mul_zero,mul_one]

private theorem slice_shear (h : Free o P) (hz : Free o Z) (i : Ix)
    {a n : ℕ} (ha : a ≤ n) :
    (shearPoly o Z (P * X o ^ a)).coeff i =
      ∑ b ∈ Finset.range (n+1), (P * X o ^ a * binom b (i o) Z).coeff
        (i.erase o + Finsupp.single o b) := by
  trans (P * binom a (i o) Z).coeff (i.erase o)
  · rw [map_mul, free_fix h, map_pow, show shearPoly o Z (X o) = X o + Z by simp [shearPoly],
        binom_sum _ _ (le_max_left a (i o)), Finset.mul_sum, coeff_sum]
    have eq j : (P * (X o ^ j * binom a j Z)).coeff i =
        if i o = j then (P * binom a j Z).coeff (i.erase o) else 0 := by
      rw [mul_comm (X o ^ j), ←mul_assoc]
      simpa only [Finsupp.erase_add_single] using slice (h.mul (free_binom hz a j)) i j (i o)
    simp_rw [eq]
    simp
  · have eq b : (P * X o ^ a * binom b (i o) Z).coeff (i.erase o + Finsupp.single o b) =
        if b = a then (P * binom b (i o) Z).coeff (i.erase o) else 0 := by
      rw [mul_right_comm,slice (h.mul (free_binom hz _ _))]
    simp_rw [eq]
    simp [ha]

theorem coeff_shear (hz : Free o Z) (i : Ix) {n : ℕ} (h : degreeOf o P ≤ n) :
    (shearPoly o Z P).coeff i =
      ∑ b ∈ Finset.range (n+1), (P * binom b (i o) Z).coeff
        (i.erase o + Finsupp.single o b) := by
  rw [as_sum P, map_sum]
  simp only [Finset.sum_mul, coeff_sum]
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have eq : monomial m (P.coeff m) = monomial (m.erase o) (P.coeff m) * X o ^ m o := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, Finsupp.erase_add_single, mul_one]
  rw [eq]
  exact slice_shear (uses_monomial (show On (m.erase o) {x | x ≠ o} by simp [on_iff]))
    hz i (degreeOf_le_iff.mp h m hm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
