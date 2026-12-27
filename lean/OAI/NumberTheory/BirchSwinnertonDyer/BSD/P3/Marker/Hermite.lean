module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Marker coordinates and finite Hermite interface

Both the ordinary and reversed orientations. In this file all orders are true
integers before taking rates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker

open BSD.P2 BSD.P2.Pencil

abbrev Number := AlgebraicClosure ℚ

namespace Ori

variable (u : Ori)

/-- The interpolation point with finite coordinate `c` in this orientation. The point
at infinity in this orientation is `u.flip.point 0`. -/
def point (c : Number) : Option Number := by
  classical
  exact if u.rev then if c = 0 then none else some c⁻¹ else some c

theorem point_flip {c} (hc : c ≠ 0) : u.flip.point c⁻¹ = u.point c := by
  cases h : u.rev <;> simp [point, h, hc]

theorem point_injective : Function.Injective u.point := by
  intro a b
  cases h : u.rev <;> by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [point, h, ha, hb]

theorem point_ne (c) : u.point c ≠ u.flip.point 0 := by
  cases h : u.rev <;> by_cases hc : c = 0 <;> simp [point, h, hc]

def termEquiv (n : ℕ) : line.HMon n ≃ Fin (n+1) where
  toFun m := ⟨m.1.x, by have := m.2; rw [line_weight] at this; omega⟩
  invFun i := ⟨⟨(), i, n-i⟩, by rw [line_weight]; dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨⟨⟩,x,y⟩,h⟩
    rw [line_weight] at h; dsimp at h
    apply Subtype.ext
    show PencilMon.mk _ x (n-x) = PencilMon.mk _ x y
    rw [show n-x=y by omega]
  right_inv _ := rfl

/-- Monomial exponent in this orientation. -/
def powIndex (n : ℕ) : line.HMon n ≃ Fin (n+1) :=
  if u.rev then (termEquiv n).trans Fin.revPerm else termEquiv n

theorem powIndex_val {n} (m : line.HMon n) :
    (u.powIndex n m).val = if u.rev then m.1.y else m.1.x := by
  unfold powIndex
  split
  · have := m.2; rw [line_weight] at this
    show n+1-(m.val.x+1) = _
    omega
  · rfl

theorem powIndex_flip {n} (m : line.HMon n) :
    (u.flip.powIndex n m).val = n - (u.powIndex n m).val := by
  have := m.2; rw [line_weight] at this
  rw [powIndex_val, powIndex_val]
  cases h : u.rev <;> simp [h] <;> omega

abbrev Vec (n : ℕ) := line.HMon n → Number
abbrev Mat (n : ℕ) := Matrix (line.HMon n) (line.HMon n) Number

def Van {n} (c : Number) (d : ℕ) (x : Vec n) : Prop :=
  (line.taylor (u.point c) n d).mulVec x = 0

end Ori

open Ori

namespace Hermite

variable {ι : Type} [Fintype ι]

/-- Interpolate a single jet through order `d`, with auxiliary vanishings, a left
cutoff `l`, and the natural right cutoff. All entries are defined over any subfield
containing the data. -/
structure Interp (u : Ori) {n : ℕ} (c : Number) (d l : ℕ) (b : ι → Number) (r : ι → ℕ)
    (A : Mat n) : Prop where
  jet (x) : u.Van c d (x - A.mulVec x)
  zero (x i) : u.Van (b i) (r i) (A.mulVec x)
  left (j i) (h : (u.powIndex n j).val < l) : A j i = 0
  right (j i) (h : l + (∑ i, r i) + d ≤ (u.powIndex n j).val) : A j i = 0
  mem (F : Subfield Number) (hc : c ∈ F) (hb : ∀ i, b i ∈ F) (j i) : A j i ∈ F

abbrev Rewrite (u : Ori) {n : ℕ} (c : Number) (d l : ℕ) (A : Mat n) : Prop :=
  Interp u c d l (fun _ : Empty => 0) (fun _ => 0) A

/-- Archimedean slack: nonnegative, and at least one unless nonarchimedean. -/
def Slack (v : AbsoluteValue Number ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ (1 ≤ a ∨ IsNonarchimedean v)

open Real (log exp)

structure Facts : Prop where
  zero (u : Ori) {n d : ℕ} (x : Vec n) :
    u.Van 0 d x ↔ ∀ i, (u.powIndex n i).val < d → x i = 0
  power (u : Ori) (n : ℕ) (c : Number) (k : ℕ) (hk : k ≤ n) :
    u.Van c k (fun i : line.HMon n =>
      let j := (u.powIndex n i).val
      (k.choose j : Number) * (-c) ^ (k-j))
  coarse (u : Ori) (n : ℕ) (c : Number) (d l : ℕ) {ι : Type} [Fintype ι]
      (b : ι → Number) (r : ι → ℕ)
      (h : l + (∑ i, r i) + d ≤ n+1)
      (hc : 0 < l → c ≠ 0) (hb : ∀ i, 0 < r i → c ≠ b i) :
    ∃ A : Mat n, Interp u c d l b r A ∧
      ∀ (v : AbsoluteValue Number ℝ) (a p : ℝ), Slack v a → 0 ≤ p →
        v c ≤ exp p → (0 < l → exp (-p) ≤ v c) →
        (∀ i, 0 < r i → v (b i) ≤ exp p ∧ exp (-p) ≤ v (c-b i)) →
        ∀ j i, v (A j i) ≤ exp ((n+1 : ℝ) * 100 * (a+p))
  sharp (u : Ori) (n : ℕ) (c : Number) (hc : c ≠ 0) (d l : ℕ) (h : l+d ≤ n+1) :
    ∃ A : Mat n, Rewrite u c d l A ∧
      ∀ (v : AbsoluteValue Number ℝ) (a : ℝ), Slack v a →
        ∀ j i, v (A j i) ≤ exp ((n+1 : ℝ) * 100 * a +
          (((u.powIndex n i).val : ℝ) - (u.powIndex n j).val) * log (v c))
  saving (u : Ori) (n : ℕ) (t : Number) (e : ℕ) (h : e ≤ n+1) :
    ∃ A : Mat n, Rewrite u t e 0 A ∧
      (∀ (v : AbsoluteValue Number ℝ) (a : ℝ), Slack v a →
        ∀ j i, v (A j i) ≤ exp ((n+1 : ℝ) * (100*a + max (log (v t)) 0))) ∧
      (∀ (v : AbsoluteValue Number ℝ) j i, v (A j i) ≤ exp ((n+1 : ℝ) * (2 * v t))) ∧
      ∀ (v : AbsoluteValue Number ℝ), IsNonarchimedean v → v t ≤ 1 →
        ∀ (s : Number), v s ≤ 1 →
          ∀ (d : ℕ) (x : Vec n) (r : ℝ), 0 ≤ r → (∀ i, v (x i) ≤ r) → u.Van s d x →
            ∀ j, v (A.mulVec x j) ≤ r * v (t-s) ^ (d-e)

end Hermite
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
