module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block.API
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Contact station for block comparison

We transfer the limiting graph's contact station assumptions (`Scene.Local`)
to the formulation used in `Obs.Block`, for all sufficiently large multiples
of the period. This connects the support derivative and the multiplier
defined using the metric, and carries over the j=2 bunching needed to control
angular separation by square-root gap (Ao1).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Set Filter World
open scoped Topology ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

open Graph Graph.HJ SphereField

/-- Properties ensured on choosing a sufficiently large block. -/
structure Prepared (s : Scene) (T : ℝ) : Prop where
  graph : (Slab.mk s.g s.Γ s.B).Graph T
  rate_src : rate s.g s.Γ s.B T s.src = 0
  rate_sink : rate s.g s.Γ s.B T s.sink = -(s.χ * T)
  rad_sink : rad s.sink = 1
  bunch : ∃ δ > 0, ∀ x, rad x = 1 → ∀ y, rad y = 1 → dist x y ≤ δ →
    8 * Real.exp (rate s.g s.Γ s.B T x / 2) * dist x y ≤
      dist (φ s.B (T, x)) (φ s.B (T, y))

variable {s : Scene} {T : ℝ}

lemma Prepared.bunch_sink (h : Prepared s T) :
    ∃ δ > 0, ∀ y, rad y = 1 → dist s.sink y ≤ δ →
      8 * Real.exp ((-s.χ * T) / 2) * dist s.sink y ≤
        dist (φ s.B (T, s.sink)) (φ s.B (T, y)) := by
  obtain ⟨δ, hδ, hb⟩ := h.bunch
  rw [neg_mul, ← h.rate_sink]
  exact ⟨δ, hδ, hb _ h.rad_sink⟩

lemma Prepared.input (h : Prepared s T) {g : V 4 → Mat 4 4}
    (normalized : ∃ g₀ : V 4 → Mat 4 4,
      (∀ p ∈ chamber (Iic 0), ContDiffAt ℝ 1 g₀ p ∧ ∃ c : ℝ, 0 < c ∧ g₀ p = c • g p) ∧
      TendsCOn 1 atTop (fun n p => g₀ (tx (seam T n + p 0) (sp p))) s.g (chamber (Icc 0 T)))
    {radius : ℝ} :
    Input (s.model radius) s.g g T s.χ :=
  ⟨normalized, h.graph, h.rate_src, h.rate_sink, h.bunch⟩

class StationAPI : Prop where
  stride {s : Scene} {k : ℕ} : s.Local k →
    ∀ᶠ n : ℕ in atTop, Prepared s (n * s.P)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block
