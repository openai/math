module

public import OAI.NumberTheory.Langlands.DegreesPair
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Definitions for gap transfer

The fee of a test, scaled perturbation data, and the listen condition
for discrepancy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {X : Type} [MetricSpace X]

def fee (D : DegreePair X) (χ a b : ℝ) (x y : X) :=
  (D.mix a b).M 1 x - D.mix a b y + dist x y ^ 2 / 2 +
    (D.surplus a b x - a*b*χ)

/-- Perturbation of a single energy, scaled to the test time. -/
structure Tap (f g : Concave X) (o : X) (a : ℝ) (J : X → ℝ) (L : ℝ) : Prop where
  pos : 0 < a
  dom : g.dom = f.dom
  hit : ∀ x ∈ f.dom, a * g x = a * f x + J x
  lip : ∀ x y, J y - J x ≤ L * dist x y
  zero : J o = 0

structure Roof (f : Concave X) (o : X) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  mem : o ∈ f.dom
  zero : f o = 0
  cap : ∀ x ∈ f.dom, f x ≤ C * dist x o

structure Whispers {X : Type} [MetricSpace X] (w : X → X → ℝ) (K : ℝ) : Prop where
  nonneg (x y) : 0 ≤ w x y
  tri (x y z) : w x z ≤ w x y + w y z
  le (x y) : w x y ≤ K * dist x y

/-- One-window test. The model pair is baseline D and edit E. -/
def Listens {X : Type} [MetricSpace X] (w : X → X → ℝ)
    (D E : DegreePair X) (χ α β p : ℝ) : Prop :=
  ∀ y ∈ D.dom, ∀ z ∈ D.dom, ∀ x x',
    w y z ≤ p * (fee D 0 α β x y + fee D 0 α β x z +
      fee E χ α β x' y + fee E χ α β x' z)

end OAI.NumberTheory.Langlands.BlochKato.SR
