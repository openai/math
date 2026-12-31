module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model

/-!
# After free extension, root in a noncentral cell

Auxiliary target for W:split.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} [Law d]

class Split (M : Model d) : Prop where
  root {w t a} {C : Cell Plane} (hC : ¬C.IsCentral)
    (n : ℕ) (hn : 0 < n) (z : ℕ → M.A w t)
    (g : ∀ i < n, Grade (z i) 0)
    (h : ∀ i < n, (M.cuts w t a).On (C.dilate ((n:ℝ)-(i:ℝ))) (z i)) :
    ∃ v, ∃ k : d.Free w v, ∃ y : M.A v t,
      Grade y 0 ∧ (M.cuts v t a).On C y ∧
      y^n + ∑ i ∈ Finset.range n, M.map (BaseLaw.cost_le k) (z i) * y^i = 0
end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
