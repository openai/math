module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Perfect

/-!
# Counting distinct roots of a quadratic

Given one root, factor the quadratic to obtain its entire root set.
It has one element when the discriminant is zero and two otherwise,
in every characteristic. Over a perfect field a zero discriminant
also guarantees the existence of a root.
-/

namespace OAI.Algebra.QuadraticDiscriminant

public section

open scoped Classical

variable {K : Type*} [Field K] {a b c r : K}

/-- Factor a quadratic with a given root, without dividing by two. -/
theorem eq_mul_of_eq_zero (ha : a ≠ 0) (hr : a * (r * r) + b * r + c = 0) (x : K) :
    a * (x * x) + b * x + c = a * (x - r) * (x - (-b / a - r)) := by
  field_simp
  linear_combination hr

theorem rootSet_eq_pair (ha : a ≠ 0) (hr : a * (r * r) + b * r + c = 0) :
    {x | a * (x * x) + b * x + c = 0} = {r, -b / a - r} := by
  ext x
  simp [eq_mul_of_eq_zero ha hr x, ha, sub_eq_zero]

theorem eq_otherRoot_iff (ha : a ≠ 0) (hr : a * (r * r) + b * r + c = 0) :
    r = -b / a - r ↔ discrim a b c = 0 := by
  have e : 2 * a * r + b = a * (r - (-b / a - r)) := by
    field_simp
    ring
  rw [discrim_eq_sq_of_quadratic_eq_zero hr, e]
  simp [ha, sub_eq_zero]

theorem card_roots_of_eq_zero (ha : a ≠ 0) (hr : a * (r * r) + b * r + c = 0) :
    Nat.card { x // a * (x * x) + b * x + c = 0 } = if discrim a b c = 0 then 1 else 2 := by
  change Set.ncard {x | a * (x * x) + b * x + c = 0} = _
  rw [rootSet_eq_pair ha hr, ← eq_otherRoot_iff ha hr]
  split
  · rename_i h
    rw [← h]
    simp
  · exact Set.ncard_pair ‹_›

theorem card_roots_of_discrim_ne_zero (ha : a ≠ 0) (hd : discrim a b c ≠ 0) :
    Nat.card { x // a * (x * x) + b * x + c = 0 } =
      if ∃ x, a * (x * x) + b * x + c = 0 then 2 else 0 := by
  split
  · rename_i h
    obtain ⟨r, hr⟩ := h
    rw [card_roots_of_eq_zero ha hr, ite_eq_right hd]
  · rename_i h
    have : IsEmpty { x // a * (x * x) + b * x + c = 0 } :=
      ⟨fun x => h ⟨_, x.property⟩⟩
    simp

variable [PerfectField K]

theorem exists_root_of_discrim_eq_zero (ha : a ≠ 0) (hd : discrim a b c = 0) :
    ∃ x, a * (x * x) + b * x + c = 0 := by
  by_cases h₂ : (2 : K) = 0
  · have : CharP K 2 :=
      (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h₂)
    have h₄ : (4 : K) = 0 := by
      rw [show (4 : K) = 2 * 2 by ring, h₂, zero_mul]
    have hb : b = 0 := by simpa [discrim, h₄] using hd
    obtain ⟨x, hx⟩ : ∃ x, x ^ 2 = -c / a := surjective_frobenius K 2 _
    exact ⟨x, by rw [← sq, hx, hb]; field_simp; ring⟩
  have : NeZero (2 : K) := ⟨h₂⟩
  exact ((discrim_eq_zero_iff ha).mp hd).exists

theorem card_roots_of_discrim_eq_zero (ha : a ≠ 0) (hd : discrim a b c = 0) :
    Nat.card { x // a * (x * x) + b * x + c = 0 } = 1 := by
  obtain ⟨r, hr⟩ := exists_root_of_discrim_eq_zero ha hd
  rw [card_roots_of_eq_zero ha hr, ite_eq_left hd]

end

end OAI.Algebra.QuadraticDiscriminant
