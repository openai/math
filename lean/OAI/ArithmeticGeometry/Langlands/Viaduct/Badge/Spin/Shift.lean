module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law

/-!
# Involutions for patching
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {r : Word → ℝ} {μ : Measure Pattern}

variable (F : Finset ℕ)

/-- Row labels off a frozen finite set. -/
def place : {x : ℕ // x ∉ F} ≃ Finset ℕ :=
  haveI : Infinite {x : ℕ // x ∉ F} :=
    Set.infinite_coe_iff.mpr F.finite_toSet.infinite_compl
  letI := Encodable.ofCountable (Finset ℕ)
  letI := Denumerable.ofEncodableOfInfinite {x : ℕ // x ∉ F}
  letI := Denumerable.ofEncodableOfInfinite (Finset ℕ)
  (Denumerable.eqv _).trans (Denumerable.eqv _).symm

def shift (g : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i ∈ F then i else (place F).symm (place F ⟨i, h⟩ ∆ g)

lemma shift_fixed (g : Finset ℕ) {i} (hi : i ∈ F) :
    shift F g i = i := dite_eq_left hi

lemma shift_twice (g h : Finset ℕ) (i : ℕ) :
    shift F h (shift F g i) = shift F (g ∆ h) i := by
  by_cases hi : i ∈ F
  · simp only [shift_fixed F _ hi]
  rw [shift, shift, dite_eq_right hi, dite_eq_right ((place F).symm _).property]
  simp [shift, hi, symmDiff_assoc]

lemma shift_square (g : Finset ℕ) : Involutive (shift F g) := by
  intro i
  rw [shift_twice, symmDiff_self]
  rw [shift]
  split
  · rfl
  rw [symmDiff_bot, Equiv.symm_apply_apply]

def turn (g : Finset ℕ) := Mosaic.read (shift F g) id

lemma turn_square (g : Finset ℕ) : Involutive (turn F g) := by
  intro z
  funext i j
  simp [turn, Mosaic.read, shift_square F g i]

lemma turn_twice (g h : Finset ℕ) (z : Pattern) :
    turn F g (turn F h z) = turn F (g ∆ h) z := by
  funext i j
  simp [turn, Mosaic.read, shift_twice]

lemma turn_preserving (M : ArrayLaw r μ) (g : Finset ℕ) :
    MeasurePreserving (turn F g) μ μ :=
  M.exchange _ _ (shift_square F g).injective injective_id

/-- Pick a finite set of coordinates coloring the chosen shifts. -/
def parity (A g : Finset ℕ) : ZMod 2 :=
  ∑ i ∈ A, if i ∈ g then 1 else 0

lemma parity_symmDiff (A g h : Finset ℕ) :
    parity A (g ∆ h) = parity A g + parity A h := by
  rw [parity, parity, parity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases u : i ∈ g <;> by_cases v : i ∈ h <;>
    simp [Finset.mem_symmDiff, u, v, CharTwo.add_self_eq_zero]

lemma parity_single (A : Finset ℕ) (i : ℕ) :
    parity A {i} = if i ∈ A then 1 else 0 := by
  simp [parity]

lemma parity_insert (A g : Finset ℕ) {i : ℕ} (hi : i ∉ g) :
    parity (insert i A) g = parity A g := by
  by_cases h : i ∈ A
  · rw [Finset.insert_eq_of_mem h]
  rw [parity, Finset.sum_insert h, ite_eq_right hi, zero_add]
  rfl

lemma swatches (h : 0 ∉ F) (A : Finset ℕ) :
    ∃ left right : ℕ → Bool, left 0 = true ∧ right 0 = false ∧
    ∀ g, parity A g = 1 → ∀ i, right (shift F g i) = left i := by
  let b := parity A (place F ⟨0, h⟩)
  let dye (c : ZMod 2) (i : ℕ) :=
    if hi : i ∈ F then false else decide (parity A (place F ⟨i, hi⟩) = c)
  refine ⟨dye b, dye (b+1), by simp [dye, h, b], by simp [dye, h, b], ?_⟩
  intro g hg i
  rw [shift]
  split
  · simp [dye, *]
  · rename_i hi
    simp only [dye, dite_eq_right ((place F).symm _).property, dite_eq_right hi,
      Subtype.coe_eta, Equiv.apply_symm_apply, parity_symmDiff, hg, add_left_inj]

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
