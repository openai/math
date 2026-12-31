module

public import OAI.Geometry.Langlands.EF.World
public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Rail prices

Part of the pure tensor-identity EF proof.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF
open NumberTheory.Langlands.Tensor

variable {k : ℕ} {A C : Type} [Finite A] [Finite C]

/-- The Euclidean-frame price of this tensor is at most `r`, in bits.
That is, for *any* ordinary price on any space, place the legs by
mapping Euclidean space into it with Lipschitz constant `L`:
the price will be at most `r L log(2)`. No height conditions. -/
def Cheap (r : ℝ) (t : (Axis k → A) → ℚ) : Prop :=
  ∀ ⦃X : Type⦄ (p : Price X ℚ), p.Law .trivial →
    ∀ (f : Flat k → X) (L : ℝ), 0 ≤ L →
      (∀ x y, p.gap .trivial (f x) (f y) ≤ L * dist x y) →
      p.eval (.pi (fun i => .single (f (axisVec i)))) t ≤
        ↑(r * L * Real.log 2)

/-- Variant of `Cheap` with an extra leg kept at the center. -/
def CheapCtx (r : ℝ) (t : (Axis k → A) → C → ℚ) : Prop :=
  ∀ ⦃X : Type⦄ (p : Price X ℚ), p.Law .trivial →
    ∀ (f : Flat k → X) (L : ℝ), 0 ≤ L →
      (∀ x y, p.gap .trivial (f x) (f y) ≤ L * dist x y) →
      p.eval (.prod (.pi (fun i => .single (f (axisVec i)))) (.single (f 0)))
          (Function.uncurry t) ≤ ↑(r * L * Real.log 2)

end OAI.Geometry.Langlands.EF
