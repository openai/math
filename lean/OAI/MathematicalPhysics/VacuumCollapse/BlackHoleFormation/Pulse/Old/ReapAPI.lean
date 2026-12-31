module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.PerturbAPI

/-!
# The chart calculation in the perturbation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

/-- The new future slab has been evolved (but not trimmed yet).
Near the triple seam it uses the quiet solution with the **same**
chart transition as for the reference bottom. -/
structure Evolved (k : ℕ) (s : Sol) (u : ℕ → Filling)
    (G : ℕ → V 4 → Mat 4 4) : Prop where
  vac {p} : p ∈ s.b.late.K → ∀ᶠ z in atTop ×ˢ 𝓝 p,
    ContDiffAt ℝ k (G z.1) z.2 ∧ Sliced (G z.1 z.2) ∧ Coord.ricci (G z.1) z.2 = 0
  tends {p} : p ∈ s.b.late.K → ∀ᶠ q in 𝓝 p,
    TendsCAt k atTop G s.G q
  overlap {p} : p ∈ s.b.lo → p ∈ s.b.hi → ∀ᶠ z in atTop ×ˢ 𝓝 p,
    Coord.pullback s.b.late.χ (G z.1) z.2 =
      Coord.pullback s.b.past.χ (u z.1).physical z.2

/-- Output of resetting AP. `y` maps new to old coordinates,
`cap` is the metric and divided curvature in the new AP chart,
`r` is the ratio as in `Fields.R`. -/
structure Reap where
  y : V 4 → V 4
  cap : Cartan.Cap
  r : V 4 → ℝ

structure Reap.Conv (k : ℕ) (ε : ℝ) (s : Sol) (u : ℕ → Filling)
    (G : ℕ → V 4 → Mat 4 4) (t : ℕ → Reap) : Prop where
  cap : CapConv k (fun i => (t i).cap) s
  through {p} : p ∈ s.b.cut → ∀ᶠ q in 𝓝 p, 0 ≤ W q →
    TendsCAt 1 atTop (fun i => (t i).y) id q
  bulk {p} : p ∈ s.b.cut → 0 < W p → TendsCAt k atTop (fun i => (t i).y) id p
  fixed (i) {q} : W q = 0 → (t i).y q = q
  early {p} : p ∈ s.b.lo → ∀ᶠ z in atTop ×ˢ 𝓝[Collar.side] p,
    Collar.Link k ε (s.b.past.χ ∘ (t z.1).y) (t z.1).r (u z.1).toCap (t z.1).cap.g z.2
  later {p} : p ∈ s.b.hi → ∀ᶠ z in atTop ×ˢ 𝓝 p,
    (t z.1).cap.g z.2 = (ε * W z.2)^2 •
      Coord.pullback (s.b.late.χ ∘ (t z.1).y) (G z.1) z.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
