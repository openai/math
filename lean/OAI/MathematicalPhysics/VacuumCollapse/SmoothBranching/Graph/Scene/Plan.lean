module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneFit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.Firm

/-!
# A plan for horizons, including continuity of their openings

The input family here is still the family of launches going deeper
and deeper, as in `SceneFit`. We strengthen the output:

* select horizons row-wise, by a fixed (noncomputable) rule;
* given also an anchor with quantitative timelikeness margin,
  achieve a continuity guarantee. This applies **within** each
  sufficiently deep row, for inputs passing a test `ok`, with the
  test itself guaranteed eventually. For continuity we only require
  convergence of the normalized metrics in C⁰ on compact sets.

Continuity of this kind is for the reflecting-boundary construction.
The quantitative margin prevents a horizon shift due to long-time
accumulated drift at the saddle-node where the return multiplier
tends to one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal Matrix.Norms.Elementwise

structure Plan where
  h : ℕ → (V 4 → Mat 4 4) → (V 4 → Mat 4 4) → Horizon
  ok : ℝ → ℕ → (V 4 → Mat 4 4) → (V 4 → Mat 4 4) → Prop

structure Plan.Valid (p : Plan) (s : Scene) (k : ℕ) (o T lo : ℝ) (L : ℝ≥0)
    (gate cap : RadGraph) (radius : ℝ) : Prop where
  output {gN g : ℕ → V 4 → Mat 4 4} : s.Fit k o T lo L gate cap gN g →
    Output k o T lo L gate cap (s.model radius) g (fun i => p.h i (gN i) (g i))
  ev_ok {gN g : ℕ → V 4 → Mat 4 4} {c : ℕ → ℝ} :
    s.Fit k o T lo L gate cap gN g →
    Expansion.Firm gN (fun t => sp (s.pinPt t)) c →
    ∀ᶠ i in atTop, p.ok (c i) i (gN i) (g i)
  cont {c : ℝ} {i : ℕ} {gN g : V 4 → Mat 4 4} {vN v : ℕ → V 4 → Mat 4 4} :
    p.ok c i gN g → (∀ᶠ j in atTop, p.ok c i (vN j) (v j)) →
    (∀ y, TendsCAt 0 atTop vN gN y) → ∀ {x}, rad x = 1 →
    TendsCAt (k-1 : ℕ) atTop
      (fun j y => (p.h i (vN j) (v j)).r (0, angle y))
      (fun y => (p.h i gN g).r (0, angle y)) x

class PlanAPI : Prop where
  plan {s : Scene} {k : ℕ} (o : ℝ) {T : ℝ} (lo : ℝ) (L : ℝ≥0) (gate cap : RadGraph)
    {radius : ℝ} {n : ℕ} (hs : s.Local k) (hk : 3 ≤ k)
    (he : T = n * s.P) (hr : s.Ready k T radius) :
    ∃ p : Plan, p.Valid s k o T lo L gate cap radius

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene
