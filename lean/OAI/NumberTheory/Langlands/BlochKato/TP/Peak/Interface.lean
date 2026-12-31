module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open ArithmeticIntersections.Measurements Spec.SE

class Interface : Prop where
  noArbitrage :
    ∀ (C : Ac.{0}) [Tensor C] [QLinear C] [Abel C] [Measured C],
      (∀ d : ℕ, Directed.Mountain C (EuclideanSpace ℝ (Fin d))) →
      ∀ X : C, 0 < len C X →
      ∀ (A : Type) [Ring A] [Algebra ℚ A], (A →+* Mor X X) →
      ∀ (ι : Type) [Fintype ι], Tap.NoArbitrage (Λ (Mom ι)) A

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
