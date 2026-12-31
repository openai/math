module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

/-!
# Drum construction data ([V] H1, N1)

A station's forge produces drums by specifying radial thickness δ
and upper width. Lower width, patch, and radial definition are
fixed through this family. This flexibility allows shrinking through
focused-wave filling and using seeds from a larger drum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Wedge Cyl

namespace Wedge

/-- Drum family. -/
structure Forge where
  b : Rates
  radial : X 4 → ℝ
  patch : ℝ
  lower : ℝ
  upper : ℝ
  top : ℝ

def Forge.drum (F : Forge) (hi δ : ℝ) : Drum where
  o := focus
  b := F.b
  r := fun x => F.radial x - δ
  upper := hi
  lower := F.lower
  patch := F.patch
  tail := δ^2

end Wedge

namespace Station

variable {c : Source.Config}

/-- Inner-side wedge, covering the horizon and its inside, with outflow and fixed geometry. -/
structure Nest (S : Station c) (D : Drum) : Prop where
  rates : D.b = S.v
  sturdy : ∃ δ, D.Sturdy δ
  inward : ∃ δ > 0, D.InwardImage S.orbit.phi δ
  guards : D.Guards S.orbit.aligned D.full
  echo : Periodic D.r S.L
  inside : ∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ D.wedge
  strict : ∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ D.punct →
    S.orbit.psi x ∈ interior D.wedge

/-- Forge giving nests for a range of upper widths and thicknesses. -/
structure Engine (S : Station c) (F : Forge) : Prop where
  upper : 0 < F.upper
  top : 0 < F.top
  sign : ∀ x ∈ tube 1, F.radial x ≤ 0 ↔ gap (S.H .inner) (S.orbit.phi x) ≤ 0
  nest : ∀ hi ∈ Icc F.upper (2*F.upper), ∀ δ ∈ Ioc 0 F.top, S.Nest (F.drum hi δ)
  slack : ∃ C > 0, ∀ hi ∈ Icc F.upper (2*F.upper), ∀ δ ∈ Ioc 0 F.top,
    let D := F.drum hi δ
    ∀ x ∈ D.full, ‖D.rel x‖ ≤ F.patch →
      D.v x ≤ D.hi (D.θ x) - D.ρ x + C * δ

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
