module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DetOrbit

/-!
# The determinant assignments

In Paper 5 (detec:blocks), the simultaneous eigenvalues
are assignments of Satake roots (`Lists.assignment`). This file provides
notation and basic lemmas.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {I : Type*} [Fintype I] (a : I → ℂˣ)

/-- The character with eigenvalues `a`. -/
def char (k : I → ℤ) : ℂ := ∏ i, (a i : ℂ) ^ k i

lemma char_ne_zero (k : I → ℤ) : char a k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (Units.ne_zero _)

lemma char_zero : char a 0 = 1 := by simp [char]

lemma char_add (k l : I → ℤ) : char a (k + l) = char a k * char a l := by
  simp [char, zpow_add₀ (Units.ne_zero _), prod_mul_distrib]

lemma char_single [DecidableEq I] (i : I) (m : ℤ) :
    char a (Pi.single i m) = (a i : ℂ) ^ m := by
  rw [char, prod_eq_single i, Pi.single_eq_same]
  · intro j _ h; simp [h]
  · simp

lemma char_injective : Function.Injective (char (I := I)) := by
  classical
  intro a b h
  ext i
  simpa only [char_single, zpow_one] using congrFun h (Pi.single i 1)

variable {n : ℕ} {Emb : Type} (d : Lists n Emb) (rt : Emb → Fin n → ℂˣ)

/-- All assignments. -/
def pool : Finset (d.High → ℂˣ) := univ.image (d.assignment rt)

lemma mem_pool {b : d.High → ℂˣ} :
    b ∈ pool d rt ↔ ∃ τ, d.assignment rt τ = b := by simp [pool]

lemma pool_nonempty : (pool d rt).Nonempty :=
  ⟨d.assignment rt 1, (mem_pool ..).mpr ⟨1, rfl⟩⟩

/-- Basic unit of mass in the uniform distribution on permutations. -/
def unitMass : ℝ := (Fintype.card (d.Block → Equiv.Perm (Fin n)) : ℝ)⁻¹

lemma unitMass_pos : 0 < unitMass d :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Probability of assignment `b`, with independent uniform permutations. -/
def prob (b : d.High → ℂˣ) : ℝ :=
  unitMass d * #{τ | d.assignment rt τ = b}

lemma le_prob {b : d.High → ℂˣ} (hb : b ∈ pool d rt) :
    unitMass d ≤ prob d rt b := by
  obtain ⟨τ, hτ⟩ := (mem_pool ..).mp hb
  apply le_mul_of_one_le_right (unitMass_pos d).le
  rw [Nat.one_le_cast]
  exact card_pos.mpr ⟨τ, by simpa using hτ⟩

lemma average_eq (k : d.High → ℤ) :
    d.average rt k = ∑ b ∈ pool d rt, (prob d rt b : ℂ) * char b k := by
  have h : ∀ τ ∈ univ, d.assignment rt τ ∈ pool d rt :=
    fun τ _ => (mem_pool ..).mpr ⟨τ, rfl⟩
  unfold Lists.average
  change _ * (∑ τ, char (d.assignment rt τ) k) = _
  rw [← sum_fiberwise_of_maps_to' h (fun b => char b k), mul_sum]
  simp [prob, unitMass, mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
