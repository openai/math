module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Round
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp

/-!
# Prescription for creating an escape (Swing)

An endpoint sphere is chosen before smallness of the perturbation.
We express the stability assertion uniformly, by nonstandard tests.
Require an order-μ error in low jets around the second horizon;
the first-order effect is specified only on its generator drift
at one angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl Ray

/-- Used with `north, target` unit. The prescription (`limit`) is in **outer cylinder**
time, with parameter `μ → 0+`. The first cylinder has a static pole at
angle `north`. The perturbations are still CSS. -/
structure SwingInput (g₀ : Pair) (north target drift : X 3)
    (g : ℋ Pair) (h : ℋ (Side → Horizon)) (pole : ℋ (ℝ → Phase 3))
    (μ : ℋ ℝ) : Prop where
  pos : Ev (0 < μ)
  small : Cv μ 0
  bi : Ev (BiAttractor g h)
  css : Ev (∀ s L, Periodic (g s) L ∧ Periodic (h s) L)
  sol : Ev (Sol (g .inner) 0 pole univ)
  fixed : Ev (∀ t, dir (pole t) = horLift .inner (h .inner) t north)
  cmp : ∀ s, MetCmp 2 (g s) 0 (g₀ s)
  err {x : ℋ (X 4)} : Ev (x 0 = 0 ∧ rad x ∈ Icc 0.2 0.3) →
    ordinary.Sym 2 (g .outer - g₀ .outer) x 1 μ ∧
    ordinary.Sym 3 (h .outer - sphereH) x 1 μ
  limit : Cv
    (μ⁻¹ • deriv (fun t => horFlow .outer (g .outer) (h .outer) 0 t target) 0)
    drift

/-- A choice of drift securing an escape.
`n` is the count parameter from `Escape` (it bounds separators,
and there's also the past tail). -/
structure Swing (g₀ : Pair) (north target drift : X 3) (n : ℕ) : Prop where
  target_shell : target ∈ shell 3
  drift_shell : drift ∈ shell 3
  tangent : target ⬝ᵥ drift = 0
  escape {g : ℋ Pair} {h : ℋ (Side → Horizon)} {pole : ℋ (ℝ → Phase 3)}
      {μ : ℋ ℝ} :
    SwingInput g₀ north target drift g h pole μ → Ev (Escape n g h pole)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
