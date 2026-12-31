module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Run
public import OAI.NumberTheory.Langlands.OC.Incarnation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Compatibility of directed prices and ordinary coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

variable {s : Scale} {F : Type} [CommRing F]

/-- Matrix admissibility corresponding to a budget. -/
structure Budget.Matrix (p : Budget s F) {X Y : Space s}
    (M : Mat X Y F) : Prop where
  grade : X.grade = Y.grade
  adm : p.adm (fun k => {x | ∃ b a, x = M k b a})

variable {C : Ac.{0}} [Tensor C] {H : Type}

/-- Compatibility hypotheses for interpreting literal prices. One also
needs directed price laws, including geometry. -/
structure Compatible (q : Directed.Price C H) (g : C → Prop)
    (p : Budget s F) (I : Incarnation s C F) : Prop where
  incarnation : I.Law p.Matrix
  good : ∀ X, g (I.atom X)
  size : ∀ (A B : Wire s) (M), p.Matrix M →
    ∀ (c : ℝ), (∀ d > c, ∀ᶠ k in s.U, ∀ b a, p.le k (M k b a) d) →
    q.size 0 0 (I.map A B M) ≤ c
  wire : ∀ (X : Space s) (t : ℝ), 0 < t →
    q.cost (.leaf (I.atom X) 0) (.leaf (I.atom X) t) (aid (I.atom X)) =
      if X.rank = 0 then ⊥ else ↑(t * Real.log X.rank)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
