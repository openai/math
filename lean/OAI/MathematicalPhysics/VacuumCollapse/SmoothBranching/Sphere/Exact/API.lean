module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Rechart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Flash

/-!
# Exact sphere optics

SB §Xc at the spherical model and the spherical anchor for both constructions.

* At the exact double the I sheet has the elementary rate dictated by `q'`
  at the I horizon, and no other rays are two-sided trapped in the I chamber.
  The analogous damping estimate includes the full filled-in E disk (with
  a much smaller rate).
* At the same model we get the sector aperture in the I chamber,
  and passage of outgoing rays with angular clearance and lens control
  into the E chamber up to walls arbitrarily close to the E double.
  The central tube and sector rule are **uniform** in the profiles.
  We also have transverse probes from the E double.
* In the split exact spheres we get strict edge and clearance for a central
  E beacon.

These are purely physical assertions. They don't include comparison with the
slightly steered spheres, or any further propagation under the very weak
comparisons used in vacuum realization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact

set_option autoImplicit false
@[expose] public section
noncomputable section

open Geometry Cyl World Set Filter
open scoped Topology

abbrev hI : Sheet := Sheet.sphere 0.1 1

/-- Optical outputs of the spherical model at the double-root setting. -/
structure Dusk (rho : ℝ) (ok : Sector.Rule) (gap : ℝ) (S : Stage) : Prop where
  css : hI.CSS (gi S.g)
  wind : ∀ x, hI.wind (gi S.g) x = 0
  grav : ∀ x, hI.grav (gi S.g) x = S.shot.κ
  strict : ∀ j, hI.Strict (gi S.g) (-1) j
  arena : ∀ {P}, 0 < P → hI.Arena (gi S.g) P 0.138 S.shot.κ
  release : Signal.HasRelease (gi S.g)
  wide : Sector.Wide rho (gi S.g)
  round : Sector.Round rho S.g
  sector : Sector.I rho ok hI (gi S.g)
  wall : Wall rho ok gap S.g
  pin : Sector.Pin rho {x | rad x = 0.17} 0.195 S.g hI (gi S.g)
  calm_i : ∀ {ν}, S.shot.κ < ν → Damping.Calm ν (gi S.g) Damping.coreI
  calm_d : ∀ {ν}, 0.0001 * S.shot.κ < ν → Damping.Calm ν (gd S.g) Damping.coreD

/-- First E root in recharted coordinates. -/
def radius (S : Stage) (R : Rechart) : ℝ :=
  R.symm.r (S.radius (S.Y - S.h))

/-- At the split anchor. -/
structure Dawn (S : Stage) (R : Rechart) : Prop where
  bounds : radius S R ∈ Ioo 0.16 0.17
  edge_eq : edge (ge (R.fabric S.g)) rim stop = Sheet.sphere (radius S R) 1
  strict : ∀ j, StrictEdge (ge (R.fabric S.g)) rim stop j
  clearance : ∀ x, rad x = 0.17 →
    Clearance (ge (R.fabric S.g)) (edge (ge (R.fabric S.g)) rim stop).gap x

class API : Prop where
  stage {δ : ℝ} (hδ : 0 < δ) :
    ∃ rho ok gap, 0 < gap ∧ Sector.Base rho ok ∅ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {S : Stage} {n : ℕ}, S.Valid n → S.m = 0 → S.δ = δ → S.ε = ε →
        Dusk rho ok gap S
  anchor {S : Stage} {n : ℕ} (h : S.Valid n) {μ C : ℝ}
      (hm : S.m = -μ^2) (hC : 1000 ≤ C) (hs : μ*C / (35*S.b) ∈ Ioo 0 1)
      (hb : Base ((Rechart.neck (μ*C / (35*S.b))).fabric S.g)) :
    let R := Rechart.neck (μ*C / (35*S.b))
    Dawn S R ∧ S.h = C*μ * (0.17 - radius S R)

export API (stage anchor)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact
