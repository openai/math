module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Shape of a matrix product YX: m rows, ℓ inner indices, n lanes (output columns). -/
structure Chunk where
  l : ℕ
  m : ℕ
  n : ℕ

namespace Chunk
variable (c : Chunk)

abbrev Col := Fin c.l
abbrev Row := Fin c.m
abbrev Lane := Fin c.n

/-- Input slots of a chunk. -/
abbrev Slot := (c.Col × c.Lane) ⊕ (c.Row × c.Col)

/-- Output entries. -/
abbrev Entry := c.Row × c.Lane

def x (i : c.Col) (j : c.Lane) : c.Slot := .inl (i,j)
def y (k : c.Row) (i : c.Col) : c.Slot := .inr (k,i)

variable {c}

/-- Geometric rates `R` (typically lower bounds on window masses)
eligible for a target payoff. -/
structure Wet (R : c.Slot → ℝ) (q : ℝ) : Prop where
  q_pos : 0 < q
  q_le : q ≤ 1/100
  rate : ∀ r, 0 < R r
  service : 0 < c.n →
    (c.l = 1 ∧ c.m = 1 ∧
      ∀ i k, (∑ j, R (c.x i j)) ≤ 4*q*R (c.y k i)) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ i j, R (c.x i j) = a) ∧ (∀ k i, R (c.y k i) = b) ∧
      c.n ≤ q^2 * (c.l:ℝ) ∧ c.l*(a+b) ≤ c.m*b)

/-- Target rate per unit output threshold: nearly the whole input rate counting X. -/
def payoff (R : c.Slot → ℝ) (q : ℝ) :=
  (1-20*q) * ∑ i, ∑ j, R (c.x i j)

end Chunk

/-- Decomposition into chunks. -/
structure Fleet where
  I : Type
  [finite : Fintype I]
  c : I → Chunk

attribute [instance] Fleet.finite

namespace Fleet
variable (F : Fleet)
abbrev Slot := (i : F.I) × (F.c i).Slot
abbrev Entry := (i : F.I) × (F.c i).Entry

def x (k : F.I) (i : (F.c k).Col) (j : (F.c k).Lane) : F.Slot :=
  ⟨k,(F.c k).x i j⟩

def y (k : F.I) (r : (F.c k).Row) (i : (F.c k).Col) : F.Slot :=
  ⟨k,(F.c k).y r i⟩

def Wet (R : F.Slot → ℝ) (q : ℝ) :=
  ∀ k, (F.c k).Wet (fun s => R ⟨k,s⟩) q

/-- Credit formula: input rate contribution scaled by output threshold, chunkwise. -/
def payoff (R : F.Slot → ℝ) (q : ℝ) (height : F.I → ℝ) :=
  ∑ k, height k * (F.c k).payoff (fun s => R ⟨k,s⟩) q

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
