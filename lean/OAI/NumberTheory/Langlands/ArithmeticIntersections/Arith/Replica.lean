module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Replica comparison

Paper 2 `fc:O7:replica`. We will only need the order comparison
(when one directed half of the distance is zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac Topology
open Filter

/-- Maybe not an isogeny: sub-bundle of a bundle
(not assumed saturated, no positivity). -/
structure Replica (R : Arith) where
  target : R.Bundle
  sub : Sb target.obj

variable {R : Arith}

def Ideal.replica (I : Ideal R) : Replica R := ⟨R.unit, I.sub⟩

namespace Replica

variable (f g : Replica R)

def quot : R.C := f.sub.quot

def Good : Prop := 0 < f.target.rank ∧ IsTorsion f.quot

/-- Normalized mass for a good replica. -/
def mass : ℝ := R.deg f.quot / f.target.rank

/-- One shrunk factor included in the other. -/
def Below : Prop :=
  (tRight g.target.obj).sub f.sub ≤ (tLeft f.target.obj).sub g.sub

end Replica

/-- Slope error bounds after centering at c. -/
def Bundle.Focused (A : R.Bundle) (c ε : ℝ) : Prop :=
  (∀ U : Sb A.obj, R.deg U.obj - c * R.rk U.obj ≤ ε * A.rank) ∧
  c * A.rank - A.deg ≤ ε * A.rank
/-- Existence of an ideal filling between replica constraints.
Special case/variant of `fc:O7:convergence`.
-/
def FillsReplicas (R : Arith) : Prop :=
  ∀ (f : ℕ → Replica R) (c m : ℝ), (∀ᶠ n in atTop, (f n).Good) →
  Tendsto (fun n => (f n).mass) atTop (𝓝 m) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (f n).target.Focused c ε) →
  -- There are lower bounds of mass arbitrarily close.
  (∀ ε : ℝ, 0 < ε → ∃ g : Replica R,
    g.Good ∧ g.mass ≤ m + ε ∧ ∀ᶠ n in atTop, g.Below (f n)) →
  ∃ I : Ideal R, I.mass = m ∧
    (∀ g : Replica R, (∀ᶠ n in atTop, g.Below (f n)) → g.Below I.replica) ∧
    (∀ g : Replica R, (∀ᶠ n in atTop, (f n).Below g) → I.replica.Below g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
