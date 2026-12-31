module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane

/-!
# Interface for the spectral extension part of the TP proof
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open SE ArithmeticIntersections.Measurements

/-- A no-arbitrage hypothesis on a class of operator rings enables
the spectral extension engine for that class. -/
@[expose] def Support : Prop :=
  ∀ Good : (A : Type) → [Ring A] → Prop,
    (∀ (ι : Type) [Fintype ι] (A : Type) [Ring A], Good A →
      ∃ _ : Algebra ℚ A, Tap.NoArbitrage (Λ (Mom ι)) A) →
    Engine Good

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
