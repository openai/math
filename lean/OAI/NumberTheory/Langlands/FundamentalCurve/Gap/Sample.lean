module

public import OAI.Probability.Langlands.Bipolar
public import Mathlib.Analysis.Real.Sqrt

/-!
# Alignment: two signs of samples
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open Probability.Langlands

open scoped BigOperators

/-- A sign sample with n columns. Read coordinates via `bipolar`. -/
abbrev Sample (I : Type*) (n : ℕ) :=
  (I × Fin n → Bool) × (I × Fin n → Bool)

variable {I S : Type*} {n : ℕ}

def row (x : I × Fin n → Bool) (i : I) (q : Fin n → ℝ) : ℝ :=
  ∑ k, bipolar (x (i,k)) * q k

/-- Matching readout, active positions on the left; the inactive edges are ignored.
The width still uses wire cost of the full permutation of bits including inactive
positions. -/
structure Match (I S : Type*) where
  p : S → Equiv.Perm I
  A : Finset I

namespace Match

variable (M : Match I S)

def r : ℕ := M.A.card

def charge (ω : Sample I n) (q : Fin n → ℝ) (s : S) : ℝ :=
  (∑ i ∈ M.A, row ω.1 i q * row ω.2 (M.p s i) q) / √M.r

def dot (ω : Sample I n) (s : S) : ℝ :=
  (∑ i ∈ M.A, ∑ k, bipolar (ω.1 (i,k)) * bipolar (ω.2 (M.p s i,k))) / √(M.r * (n : ℝ))

end Match

/-- Hyperoctahedral signed permutation. -/
abbrev SignedPerm (n : ℕ) := (Fin n → Bool) × Equiv.Perm (Fin n)

namespace SignedPerm

variable (σ : SignedPerm n)

/-- Route column k to σ(k) with sign indexed by k. -/
def columns : Equiv.Perm (I × Fin n → Bool) where
  toFun x ik := xor (x (ik.1, σ.2.symm ik.2)) (σ.1 (σ.2.symm ik.2))
  invFun y ik := xor (y (ik.1, σ.2 ik.2)) (σ.1 ik.2)
  left_inv x := funext fun ⟨_,_⟩ => by simp
  right_inv y := funext fun ⟨_,_⟩ => by simp

def move : Equiv.Perm (Sample I n) :=
  (σ.columns).prodCongr (σ.columns)

def pull (q : Fin n → ℝ) (k : Fin n) : ℝ :=
  bipolar (σ.1 k) * q (σ.2 k)

theorem bipolar_columns (x : I × Fin n → Bool) (i : I) (k : Fin n) :
    bipolar (σ.columns x (i,σ.2 k)) = bipolar (x (i,k)) * bipolar (σ.1 k) := by
  simp [columns]
  cases x (i,k) <;> cases σ.1 k <;> simp

theorem row_columns (x : I × Fin n → Bool) (i : I) (q : Fin n → ℝ) :
    row (σ.columns x) i q = row x i (σ.pull q) := by
  refine (Fintype.sum_equiv σ.2 _ _ (fun k => ?_)).symm
  simp [pull, bipolar_columns, mul_assoc]

end SignedPerm

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
