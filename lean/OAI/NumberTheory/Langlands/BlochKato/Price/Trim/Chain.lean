module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Action

/-! # Price chains: Input for trims, output for arcs -/

set_option autoImplicit false
open Filter Topology NNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac

@[expose] public section

namespace Trim

variable {C : Ac} [Tensor C] {X Y : C}

def vertical (f : Mor X Y) :=
  bip.lift (f ⊗ₐ aid X) (aid X ⊗ₐ f)

def horizontal (f : Mor X Y) :=
  bip.desc (f ⊗ₐ aid Y) (aid Y ⊗ₐ f)

/-- The laws we need on splitting a segment at one interior point.
Here p and q are the relative lengths on the left and right.
The three rank dimensions should be equal. -/
structure Triple (p q : ℝ) (r l t : Rank C) : Prop where
  compose {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) :
    r.val (f ≫ₐ g) ≤ l.val f ^ p * t.val g ^ q
  scalar_left (a : Mor (tUnit C) (tUnit C)) : r.val a = l.val a ^ p
  scalar_right (a : Mor (tUnit C) (tUnit C)) : r.val a = t.val a ^ q
  swap_left {X Y : C} (f : Mor X Y) (h : 0 < r.dim Y) :
    (l.val f / r.dim Y) ^ p ≤ r.val f / r.dim Y +
      (2 : ℝ≥0) ^ (-p) * (l.val (horizontal f) / (r.dim Y)^2) ^ p
  swap_right {X Y : C} (f : Mor X Y) (h : 0 < r.dim X) :
    (t.val f / r.dim X) ^ q ≤ r.val f / r.dim X +
      (2 : ℝ≥0) ^ (-q) * (t.val (vertical f) / (r.dim X)^2) ^ q

structure Chain (T : Set ℝ) (s : ℝ → ℝ → Rank C) : Prop where
  sub : T ⊆ Set.Icc 0 1
  zero : 0 ∈ T
  one : 1 ∈ T
  dim {i j : ℝ} : i ∈ T → j ∈ T → i < j → (s i j).dim = (s 0 1).dim
  triple {i m j : ℝ} : i ∈ T → m ∈ T → j ∈ T → i < m → m < j →
    Triple ((m - i)/(j - i)) ((j - m)/(j - i)) (s i j) (s i m) (s m j)

class ChainExtension : Prop where
  exists_chain {C : Ac} [Tensor C] (r : Rank C) (T : Set ℝ) :
    T.Finite → T ⊆ Set.Icc 0 1 → 0 ∈ T → 1 ∈ T →
    ∃ s, Chain T s ∧ s 0 1 = r

class TrimAPI : Prop where
  action (C : Ac) [Tensor C] : Action C
  eq_trim {C : Ac} [Tensor C] {T : Set ℝ} {s : ℝ → ℝ → Rank C}
      (h : Chain T s) {i j : ℝ} :
    i ∈ T → j ∈ T → i < j → s i j = (s 0 1).trim i j

end Trim

end

end OAI.NumberTheory.Langlands.BlochKato.Price
