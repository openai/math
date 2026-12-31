module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sign of the low list
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

variable {n : ℕ} {E : Type}

private lemma count_down [Fintype E] [DecidableEq E] (w : List (Letter E)) :
    w.countP Letter.down = ∑ e : E, w.count ⟨e,true⟩ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.countP_cons, ih]
    rcases a with ⟨e, _|_⟩ <;> simp [List.count_cons, Finset.sum_add_distrib]

/-- With L even, total exponent of the outward-pair sign of cyclic:flag is even. -/
public lemma sign_even [Finite E] (d : Lists n E) (h : Even d.L) :
    Even ((n-1) * d.outbounds.flatten.countP Letter.down) := by
  classical
  let := Fintype.ofFinite E
  rw [count_down]
  obtain ⟨m,hm⟩ := h
  have eq : n * d.L / 2 = n * m := by rw [hm, mul_add]; omega
  simp only [d.count_out, eq, Finset.sum_const, smul_eq_mul, Nat.even_mul]
  simp only [Nat.even_iff]
  omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
