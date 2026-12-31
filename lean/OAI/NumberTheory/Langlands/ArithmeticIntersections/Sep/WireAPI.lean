module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Price

/-!
# Two-wire lower bound

Interface for P1 sep existence auxiliary step.
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Tri

variable (F : Type) [Field F] (W : Type)

/-- Bare pair of wires, going respectively to bath and center. -/
def twoWire : Tri F (W × W) W W where
  mat := Matrix.of fun ijb c ↦ if ijb.1 = (ijb.2, c) then 1 else 0
  score _ := 0

/-- Pair of wires with possibility also of swapping destinations. -/
def swapWire : Tri F (W × W) W (W ⊕ W) :=
  (twoWire F W).cat
    ((twoWire F W).reindex (Equiv.prodComm W W) (.refl _) (.refl _))

end Tri

/-- The two-wire volume reaches the square-root-log scale infinitely often along
the dyadic-power series on any nontrivial alphabet. -/
class WireAPI : Prop where
  lower :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F} [Field F] {p : Price ℂ F}, p.MetricLaw .trivial →
        ∀ (D : Type) [Fintype D], 2 ≤ Fintype.card D →
          ∃ᶠ k : ℕ in atTop,
            c * √(2^k * Real.log (Fintype.card D)) ≤
              (Tri.swapWire F (Fin (2^k) → D)).vol p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
