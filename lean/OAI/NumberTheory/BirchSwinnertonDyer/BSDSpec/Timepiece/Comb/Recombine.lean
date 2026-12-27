module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recombination and commuting operators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

variable {A : Type*} [Ring A] [Calculus A]
variable {G : Grid A} {P : G.Pair} {r : ℝ} {J : Type} [Fintype J] {s : J → ℝ}
variable {U : Slot P r} {V : ∀ j, Slot P (s j)} {p : J → LM Bool A}

/-- The basic equations for the recombination from a branch family
(`Split`, before establishing support). -/
structure Loads (U : Slot P r) (V : ∀ j, Slot P (s j)) (p : J → LM Bool A) : Prop where
  projects (i) : (V i).Restricts U
  output (j) : U.rep * p j = p j
  input (j) : p j * (V j).rep = p j
  read (i j) : (V i).rep * p j = if i = j then (V i).rep else 0
  surjective : ∑ j, p j = U.rep

namespace Loads
variable {R : Type*} [Ring R]

private theorem enter (h : Loads U V p) (i α a) :
    p i * (V i).write α a = p i := by
  rw [← h.input i, mul_assoc]
  exact congrArg (p i * ·) ((V i).common false 0 α a)

private theorem readWrite (h : Loads U V p) (α a i j) :
    (V i).write α a * (U.write α a * p j) =
      if i = j then (V i).write α a else 0 := by
  have hrep : (V i).write α a * (V i).rep = _ := (V i).common α a false 0
  rw [← hrep, mul_assoc]
  have hprod : (V i).rep * U.write α a = (V i).rep := by
    have h₁ : (V i).rep * U.rep = (V i).rep := h.projects i
    have h₂ : U.rep * U.write α a = U.rep := U.common ..
    rw [← h₁, mul_assoc, h₂]
  rw [← mul_assoc (V i).rep, hprod, h.read]
  split <;> simp

private theorem detect (h : Loads U V p) (φ : LM Bool A →+* R)
    (α : Bool) (a : ℝ) (x : R) (hu : φ (U.write α a) * x = x)
    (hv : ∀ i, φ ((V i).write α a) * x = 0) : x = 0 := by
  have hx : φ U.rep * x = 0 := by
    rw [← h.surjective, map_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← h.enter i α a, map_mul, mul_assoc, hv, mul_zero]
  have hh : U.write α a * U.rep = U.write α a := U.common ..
  rw [← hu, ← hh, map_mul, mul_assoc, hx, mul_zero]

theorem commute (h : Loads U V p) (φ : LM Bool A →+* R)
    (z : R) (α : Bool) (a : ℝ) (hu : Commute z (φ (U.write α a)))
    (hv : ∀ i, Commute z (φ ((V i).write α a))) (j : J) :
    Commute z (φ (U.write α a * p j)) := by
  apply sub_eq_zero.mp
  apply h.detect φ α a
  · have h₁ : φ (U.write α a) * φ (U.write α a * p j) =
        φ (U.write α a * p j) := by
      rw [← map_mul, ← mul_assoc, U.common]
    rw [mul_sub, ← mul_assoc, ← hu.eq, mul_assoc, h₁, ← mul_assoc _ _ z, h₁]
  · intro i
    rw [mul_sub, ← mul_assoc, ← (hv i).eq, mul_assoc, ← mul_assoc _ _ z, ← map_mul,
        h.readWrite]
    split
    · exact sub_eq_zero.mpr (hv i)
    · simp

end Loads

namespace Split

/-- Any operator commuting with given band rewrites on total slot and branches
commutes with the corresponding recombination operators. After application of
any ring homomorphism (to allow spectators). -/
theorem commute_recombine (D : Split U V) {R : Type*} [Ring R]
    (φ : LM Bool A →+* R) (z : R) (α : Bool) (a : ℝ)
    (hu : Commute z (φ (U.write α a)))
    (hv : ∀ i, Commute z (φ ((V i).write α a))) (j : J) :
    Commute z (φ (U.write α a * D.put j)) := by
  have h : Loads U V D.put :=
    ⟨D.projects, D.output, D.input, D.read, D.surjective⟩
  exact h.commute φ z α a hu hv j

variable {P' : G.Pair} {r' : ℝ} {J' : Type} [Fintype J'] {s' : J' → ℝ}
variable {U' : Slot P' r'} {V' : ∀ j, Slot P' (s' j)}

/-- Recombination version of commutation at the common root. -/
theorem leaf_recombine (D : Split U V) (D' : Split U' V')
    (huu : Leaf U U') (huv : ∀ j', Leaf U (V' j'))
    (hvu : ∀ j, Leaf (V j) U') (hvv : ∀ j j', Leaf (V j) (V' j'))
    (a b : ℝ) (j : J) (j' : J') :
    Commute (onAxes xy (U.write false a * D.put j))
      (onAxes yz (U'.write true b * D'.put j')) :=
  D'.commute_recombine (onAxes yz) _ true b
    (D.commute_recombine _ _ false a
      (huu a b).symm (fun i ↦ (hvu i a b).symm) j).symm
    (fun i' ↦ (D.commute_recombine _ _ false a
      (huv i' a b).symm (fun i ↦ (hvv i i' a b).symm) j).symm) j'

end Split

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
