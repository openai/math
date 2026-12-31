module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs

/-!
# North-south dynamics

On a periodic interior horizon (V B2.2). Use generator dynamics
`horFlow` in angles. `NorthSouth` asks pointwise (in initial angle)
convergence off the exceptional pole, plus quantitative hyperbolicity
at both poles. No need to separately ask uniformity on compact sets.

See `Rate` for rate consequences; `PoleTransfer` for persistence.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Filter Topology

def Orbit.ang (p : Orbit) (t : ℝ) := StableAttractors.ang (p.p t).1

def Orbit.On (p : Orbit) (s : Side) (h : Horizon) :=
  ∀ t, p.ang t ∈ shell 3 ∧ dir (p.p t) = horLift s h t (p.ang t)

/-- Hyperbolic generator source and sink. -/
structure HyperPair (g : GField) (L : ℝ) (h : Horizon) (N S : Orbit) : Prop where
  north : IsOrbit g L N
  south : IsOrbit g L S
  liftN : N.On .inner h
  liftS : S.On .inner h
  distinct : ∀ t, N.ang t ≠ S.ang t
  hyperN : ∃ b < (0 : ℝ), ∃ B : ℝ, ∀ t u : ℝ, u ≤ t →
    ‖fderiv ℝ (horFlow .inner g h t u) (N.ang t)‖ ≤ B * Real.exp (b * (t-u))
  hyperS : ∃ b < (0 : ℝ), ∃ B : ℝ, ∀ t u : ℝ, t ≤ u →
    ‖fderiv ℝ (horFlow .inner g h t u) (S.ang t)‖ ≤ B * Real.exp (b * (u-t))

/-- Generator source and sink; all other generators come from the
former and go to the latter. -/
structure NorthSouth (g : GField) (L : ℝ) (h : Horizon) (N S : Orbit) :
    Prop extends HyperPair g L h N S where
  emanate : ∀ t, ∀ θ ∈ shell 3, θ ≠ S.ang t →
    Tendsto (fun u => dist (horFlow .inner g h t u θ) (N.ang u)) atBot (𝓝 0)
  arrive : ∀ t, ∀ θ ∈ shell 3, θ ≠ N.ang t →
    Tendsto (fun u => dist (horFlow .inner g h t u θ) (S.ang u)) atTop (𝓝 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
