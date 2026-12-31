module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI

/-!
# Geometric certificate from a star core

Parts we need for gluing the core. Besides a filled chamber through a
trim strictly past the radial graph, we use its pre side and horizon
profile from the *auxiliary* field, and smoothness through the regular
generators after repair.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build

set_option autoImplicit false

@[expose] public section

open Filter Set ADS.Star World World.Panel
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A trim wide enough for the given graph. -/
def Wide (c : Core) (s : Trim) : Prop :=
  ∀ t ≤ (0 : ℝ), ∀ x : V 3, rad x = 1 → c.h.r (t, x) ∈ Ioo (radiusAt 1) (s.r (t, x))

/-- Chamber panel, graph data, auxiliary and repaired passage properties.
These supplement `Star.Clean`, which includes basic graph bounds. -/
structure Cert (r : ℕ) (c : Core) : Prop where
  fills : ∃ (s : Trim) (top : Data),
    Fills c.lam ((r : ℕ∞ω) + 1) c.gi c.repaired s c.d top ∧
    c.fold = foldData c.d c.gi top ∧ Wide c s
  graph : c.h.Smooth (Iic 0)
  null_ge : c.h.Null c.ge (Iic 0)
  reg_ge : ∀ p : V 4, p 0 ≤ 0 →
    ContDiffAt ℝ 1 c.ge p ∧ ∀ᶠ q in 𝓝 p, Sliced (c.ge q)
  brief : c.h.BriefPast c.ge (Iic 0)
  agrees : ∀ ⦃p⦄, p ∈ eCoords → c.h.gap p ≤ 0 → c.repaired p = c.ge p
  smooth : ∀ ⦃p⦄, p ∈ eCoords → c.h.gap p ≤ 0 →
    (c.h.gap p = 0 → c.h.mark p ≠ c.h.star) →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c.repaired q

class FromKit [CoreKit] : Prop where
  cert {r : ℕ} {c : Core} (h : good r c) : Cert r c

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build
