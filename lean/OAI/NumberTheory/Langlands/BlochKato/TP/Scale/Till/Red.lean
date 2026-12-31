module

public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Ideal

/-!
# Perturbation algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

variable {R : Type} [Ring R]

/-- Expense categories for maps in an endomorphism ring. "Affordable" maps form a subring. A
left-and-right ideal "red" consists of maps so small that a perturbation of the identity by a
red map admits an affordable left inverse. -/
structure Till (B red : R → Prop) : Prop where
  zero : red 0
  one : B 1
  neg : ∀ {x}, B x → B (-x)
  add : ∀ {x y}, B x → B y → B (x + y)
  mul : ∀ {x y}, B x → B y → B (x * y)
  sub : ∀ {x}, red x → B x
  rm : ∀ {x y}, red x → B y → red (x * y)
  mr : ∀ {x y}, B x → red y → red (x * y)
  addred : ∀ {x y}, red x → red y → red (x+y)
  left_inv : ∀ {x}, red x → ∃ y, B y ∧ y * (1 - x) = 1

namespace Till

variable {B red : R → Prop} (h : Till B red)

private def bank (h : Till B red) : Subring R where
  carrier := {x | B x}
  zero_mem' := h.sub h.zero
  one_mem' := h.one
  neg_mem' := h.neg
  add_mem' := h.add
  mul_mem' := h.mul

private theorem left {x : R} (hx : x - 1 ∈ (⊥ : Ideal R).jacobson) : ∃ y, y*x = 1 := by
  obtain ⟨y, h⟩ := Ideal.mem_jacobson_iff.mp hx 1
  exact ⟨y, by simpa [mul_sub, sub_eq_zero] using h⟩

private theorem unit {x : R} (hx : x - 1 ∈ (⊥ : Ideal R).jacobson) : IsUnit x := by
  obtain ⟨y, hy⟩ := left hx
  obtain ⟨z, hz⟩ := left (x := y) (by
    simpa [mul_sub, hy] using neg_mem ((⊥ : Ideal R).jacobson.mul_mem_left y hx))
  have eq : x = z := by rw [← one_mul x, ← hz, mul_assoc, hy, mul_one]
  exact ⟨⟨x, y, eq.symm ▸ hz, hy⟩, rfl⟩

private theorem jac (x : h.bank) (hx : red (x:R)) : x ∈ (⊥ : Ideal h.bank).jacobson := by
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hy : B (y:R) := y.property
  obtain ⟨z, hz, e⟩ := h.left_inv (h.mr (h.neg hy) hx)
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [Ideal.mem_bot, sub_eq_zero]
  apply Subtype.ext
  change z * (y:R) * (x:R) + z = 1
  rw [mul_assoc, add_comm]
  rwa [neg_mul, sub_neg_eq_add, mul_add, mul_one] at e

include h

theorem unit_plus {x : R} (hx : red x) : IsUnit (1 + x) := by
  let a : h.bank := ⟨x, h.sub hx⟩
  exact (unit (x := 1+a) (by simpa using h.jac a hx)).map h.bank.subtype

variable {I J L S : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L] [Ring S]

/-- Matrix Nakayama. -/
theorem unit_matrix_plus (M : Matrix I I R) (hM : ∀ i j, red (M i j)) : IsUnit (1 + M) := by
  let m : Matrix I I h.bank := Matrix.of fun i j => ⟨M i j, h.sub (hM i j)⟩
  let f := (h.bank.subtype.mapMatrix (m := I))
  suffices IsUnit (1+m) by
    have e : f m = M := rfl
    simpa only [map_add, map_one, e] using this.map f
  apply unit
  rw [add_sub_cancel_left, ← Ideal.matrix_bot]
  exact Ideal.matrix_jacobson_le _ ((Ideal.mem_matrix ..).mpr (fun i j => h.jac _ (hM i j)))

theorem sum_red {S' : Type} (x : S' → R) (hx : ∀ s, red (x s)) (t : Finset S') :
    red (∑ s ∈ t, x s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.zero
  | insert s t ht ih => rw [Finset.sum_insert ht]; exact h.addred (hx _) ih

variable (φ : S →+* R) (hφ : ∀ s, B (φ s))
  (m : L → Matrix I J S) (n : L → Matrix J I S)
  (e : ∑ l, m l * n l = 1)

include e in
omit h in
private theorem mapped : ∑ l, (m l).map φ * (n l).map φ = 1 := by
  apply Eq.trans _ ((congrArg (φ.mapMatrix (m := I)) e).trans (map_one _))
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ext i j
  exact (φ.map_matrix_mul (m _) (n _) i j).symm

include hφ e

/-- Perturbing the left factors of a matrix identity `∑ m n = 1`. -/
theorem perturb_left (m' : L → Matrix I J R)
    (herr : ∀ l i j, red (m' l i j - φ (m l i j))) :
    IsUnit (∑ l, m' l * (n l).map φ) := by
  let E := ∑ l, (m' l - (m l).map φ) * (n l).map φ
  rw [show (∑ l, m' l * (n l).map φ) = 1 + E by
    simp [E, Matrix.sub_mul, Finset.sum_sub_distrib, mapped φ m n e]]
  apply h.unit_matrix_plus
  intro i j
  dsimp [E]
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  apply h.sum_red
  intro l
  apply h.sum_red
  intro k
  exact h.rm (herr _ _ _) (hφ _)

/-- Perturbing the right factors of a matrix identity `∑ m n = 1`. -/
theorem perturb_right (n' : L → Matrix J I R)
    (herr : ∀ l i j, red (n' l i j - φ (n l i j))) :
    IsUnit (∑ l, (m l).map φ * n' l) := by
  let E := ∑ l, (m l).map φ * (n' l - (n l).map φ)
  rw [show (∑ l, (m l).map φ * n' l) = 1 + E by
    simp [E, Matrix.mul_sub, Finset.sum_sub_distrib, mapped φ m n e]]
  apply h.unit_matrix_plus
  intro i j
  dsimp [E]
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  apply h.sum_red
  intro l
  apply h.sum_red
  intro k
  exact h.mr (hφ _) (herr _ _ _)

end Till

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
