module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEnds

/-!
# The ray convention

A property to go with the reading theorems. It ensures our convention
(`Ray`, conformal affine time, through arrival with continuous velocity)
describes **all** the light rays, including at the rough boundary. Namely,
an intrinsically physical null geodesic ending at the event (with just
an endpoint limit required) has such a parametrization; and conversely.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

variable {N : Mfd 4}

/-- A light signal in the physical region until (not including) arrival y.
The parameter is physical affine time on an interval `[0,b)` (b may be
infinite). `p` records both point and velocity. -/
structure Leg (g : Lor N) (M : Set N) (y : N) (I : Set ℝ) (p : ℝ → Tangent N) : Prop where
  interval : I.OrdConnected
  start : IsLeast I 0
  half : ∀ t ∈ I, ∃ s ∈ I, t < s
  mem : ∀ t ∈ I, (p t).base ∈ M
  geo : g.GeoOn p I
  causal : ∀ t ∈ I, g.IsCausal (p t)
  null : ∀ t ∈ I, g.normSq (p t) = 0
  nz : ∀ t ∈ I, (p t).vec ≠ 0
  finish : Tendsto (fun t => (p t).base) (upperEnd I) (𝓝 y)

/-- `p` and `r` trace the same ray, with photon covectors proportional by a
single positive factor throughout. -/
def InSync (h g : Lor N) (I : Set ℝ) (r p : ℝ → Tangent N) : Prop :=
  ∃ s : ℝ → ℝ, s '' I = Ico 0 1 ∧ StrictMonoOn s I ∧ s 0 = 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ I, (r (s t)).base = (p t).base ∧
      ∀ v, obsFreq h v (r (s t)) = c * obsFreq g v (p t)

structure Covers (h g : Lor N) (M B : Set N) : Prop where
  of_leg : ∀ {y I p}, y ∈ B → Leg g M y I p →
    ∃ r, Ray h M (p 0).base y r ∧ InSync h g I r p
  of_ray : ∀ {x y r}, y ∈ B → Ray h M x y r →
    ∃ I p, Leg g M y I p ∧ InSync h g I r p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
