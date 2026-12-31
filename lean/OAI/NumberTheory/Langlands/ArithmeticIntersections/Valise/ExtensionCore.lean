module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import Mathlib.Order.Filter.CardinalInter

/-!
# Returning cuts along a countable ultrapower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable {R : Arith}

def Affordable (A : R.Bundle) (X : ℕ → A.Cut) (ε c : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ Y, dist (X n) Y < ε ∧ (c : EReal) ≤ A.d Y

def Fits (A : R.Bundle) (X : ℕ → A.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c, Affordable A X ε c

def Priced (A : R.Bundle) (X : ℕ → A.Cut) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Affordable A X ε (c - ε)

theorem Priced.fits {A : R.Bundle} {X : ℕ → A.Cut} {c} (h : Priced A X c) : Fits A X :=
  fun ε he => ⟨_, h ε he⟩

/-- A filter and a relation linking cut sequences to their limits,
as returned to the original arithmetic. -/
structure Loop (R : Arith) (κ : Cardinal.{0}) where
  ι : Type
  F : Filter ι
  ne : F.NeBot
  big : CardinalInterFilter F κ
  link (A : R.Bundle) (X : ℕ → A.Cut) (x : ι → A.Cut) : Prop
  load {A X} : Fits A X → ∃ x, link A X x
  const (A) (X) : link A (fun _ => X) (fun _ => X)
  sup {A X Y x y} : link A X x → link A Y y →
    link A (fun n => X n ⊔ Y n) (fun i => x i ⊔ y i)
  inf {A X Y x y} : link A X x → link A Y y →
    link A (fun n => X n ⊓ Y n) (fun i => x i ⊓ y i)
  push {A B : R.Bundle} {X x} (f : Mor A.gen B.gen) : link A X x →
    link B (fun n => f.push (X n)) (fun i => f.push (x i))
  tensor {A B X Y x y} : link A X x → link B Y y →
    link (A.tensor B) (fun n => (X n).tensor (Y n)) (fun i => (x i).tensor (y i))
  gap_eq {A X Y x y c} : link A X x → link A Y y →
    Tendsto (fun n => gap (X n) (Y n)) atTop (𝓝 c) → ∀ᶠ i in F, gap (x i) (y i) = c
  degree {A X x c} : link A X x → Priced A X c → ∀ᶠ i in F, (c : EReal) ≤ A.d (x i)
  window {A B X Y x y} : link A X x → link B Y y →
    ∀ {v : R.Place} (s : Specialization v) [s.Good] (a b)
      (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)),
      (∀ n, f.push (s.sp a b A (X n)) = s.sp a b B (Y n)) →
        ∀ᶠ i in F, f.push (s.sp a b A (x i)) = s.sp a b B (y i)

attribute [instance] Loop.ne
-- `Loop.big` not instance: κ metavariable dependent.

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
