module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Optimality of the time exponent

The last part of ADa2: the comparison that makes the log exponent
(results on visible collapse) sharp.

Along **any** data converging smoothly to empty, not just the examples,
we have smooth existence through wall time E^(-1+θ), for each 0<θ<1 on
a tail. Here E is the absolute energy, for the marked time translation.
More precisely:

* Use the spacetime-jet smooth topology from ADf3.
* As in ADb1, E = absolute value of Q(∂ₜ). See also
  the reflecting results for the geometric interpretation
  in terms of the stress of the actual spacetime.
  Also, the signed time charge here is nonnegative.
  If E = 0, read the time as infinite (existence through every finite time).
* Smooth existence means a full smooth marked slab in the greatest
  development. In fact for any fixed derivative order we get uniform
  smallness of the geometry in compactified coordinates there.

This is a comparison as in the appeal to Theorem D of
“Smooth nonlinear instability of four-dimensional vacuum anti-de Sitter
space”, adapted here specifically to the optimality assertion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

section
namespace Optimal

open scoped Matrix.Norms.Elementwise

def Optimality : Prop :=
  ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (δ : ℝ), 0 < δ →
    ∃ O : Set IData, IData.Open O ∧ Rep.data bg ∈ O ∧
      (∀ d ∈ O, ∃ X : Universe, X.MG ∧ X.data = d) ∧
      ∀ X : Universe, X.MG → X.data ∈ O →
        let E := |X.data.charges.1|
        0 ≤ X.data.charges.1 ∧
        E ≤ δ ∧
        ∀ T : ℝ, 0 < T → (0 < E → T ≤ E ^ (-1 + θ)) →
          (∀ p : cyl, p.1 ∈ Set.Icc 0 T → p ∈ X.W.dom X.future) ∧
          ∃ a : Rep, X.Match T a ∧ ∀ p ∈ earlySlab T, jnorm k (a - bg) p ≤ δ

end Optimal
end

/-- A marked match implies existence through this wall time,
including every wall event in the closed slab. -/
theorem Universe.Match.wall_time {X : Universe} {a : Rep} {T : ℝ}
    (h : X.Match T a) (p : cyl) (hp : p.1 ∈ Set.Icc 0 T) : p ∈ X.dom := by
  obtain ⟨D, sub, _, _, _, e, _⟩ := h.slab
  have z := defZ_cylMap p
  have f : cylMap p ∈ a.wall.face D := ⟨sub ⟨defZ_nonneg.mp z.ge, hp⟩, z⟩
  exact ⟨_, e.face f, (e.mark f).trans (a.mark_cylMap p)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
