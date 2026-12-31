module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.CoreFlight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo

open Stabilization

/-!
# Physical ray bounds from clean sites

For probes centered on the opposite side too: sights from E give
full flights in either direction in original Cartesian coordinates.
No clash with marks in I.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Rig

open Set Filter Real
open Cyl hiding face
open Bichar PRS
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Stab.Port PRS.Flight Geometry
open Stabilization.Branching.Cal

/-- Shell seen from one side. -/
@[simp] def side (s : Shell) : Bool → Shell
  | false => s
  | true => s.rev

/-- Uniform optical chart and cost estimates around an actual port ray. -/
structure Clear (s : Shell) (b : Bool) (v : Sky) (B ν : ℝ) : Prop where
  through (q) : Geo.through s.g v q
  clean (q) : s.g =ᶠ[𝓝 (atQ s.g v q).1] s.f
  same (q) : atQ s.g v q = atQ s.f v q
  bounds (q) : Flight.Bounds B ν (met s.g) v.1 v.2 q
  lens (q) : Flight.Lens B ν (met s.g) v.1 v.2 q
  away (q z) : (side s (!b)).sheet.gap z ≤ 0 →
    rad (atQ s.g v q).1 ≤ Flight.cost B ν v.1 q * dist (atQ s.g v q).1 (into (!b) z)

class SightAPI [SiteCore] : Prop where
  complete {φ : Farm} {r : ℝ} {s : Shell} {b} {u : Sky} :
    Header φ r s → Sight φ (side s b) u.1 u.2 →
    ∀ q, let v := toCart s.g b u
      through s.g v q ∧ s.g =ᶠ[𝓝 (atQ s.g v q).1] s.f ∧ atQ s.g v q = atQ s.f v q
  clear {φ : Farm} {r : ℝ} {s : Shell} {b} {u : Sky} :
    Header φ r s → Sight φ (side s b) u.1 u.2 → rad (sp u.1) < φ.rho →
    ∃ B ≥ 1, ∀ᶠ v in 𝓝 (toCart s.g b u), Clear s b v B (Flight.rate φ.θ.S)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo
