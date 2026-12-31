module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Raw
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Plant

/-!
# Depth choice for the working section

For size `L=2^n`, choose depth `i` by rounding `(b/r) n` down
(`M=2^r`). Thus `L^{-b} ≤ τ < M L^{-b}`. Access to all
NC-predicted depth-dependent data works with this choice.
-/

open Filter OAI.MathematicalPhysics.NewtonianGravity.NC

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two.Final

variable {d : ℕ}

@[expose] public section

/-- Depth selection. -/
structure DepthLaw (P : Plant d) (k : Knobs) (i : ℕ → ℕ) : Prop where
  rounded (n) : i n = ⌊k.b / P.radix * n⌋₊
  tendsto : Tendsto i atTop atTop
  scale (n) : P.τ (i n) ∈ Set.Icc (size n (-k.b)) (P.M * size n (-k.b))
  predict {α : Type} {C : Ctx α} {n : α → ℕ} (hn : Runs .nc C n) (pn : C.Poly n) :
    Runs .nc C (i ∘ n) ∧ C.Poly (i ∘ n) ∧ RunsR .nc C (P.τ ∘ i ∘ n)

end

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
