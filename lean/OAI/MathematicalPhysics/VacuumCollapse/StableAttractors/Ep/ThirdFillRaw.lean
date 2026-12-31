module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint.Defs

-- internal

/-!
# Template and raw metric prior to the cavity solve (EFill.2)

On the working zone the template has the regularity needed for the
cavity solver and the premetric agrees with the clipping on the wedge.
Use `pretop`, `preg`; see `Fill.raw` in `RawAPI` for properties.
Both are in Eulerian coordinates (inner cylinder).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Wedge Cyl ER Set Filter Topology

/-- Raw template: high regularity on the full working zone,
to which a small cavity correction will later be added. -/
def pretop [Epoch] : ℋ TenF := /-impl-/
  Paint.template

/-- Premetric: clip and template glued (wedge / cavity).
Very close to the installed background in value. -/
def preg [Epoch] : ℋ TenF := /-impl-/
  Paint.pre

namespace Fill

/-- Properties on the working zone.

* Size/regularity estimates: both metrics eventually regular
  through every fixed order (`reg`, `band`); K-band for the template
  with sharper bounds (`high`, in rim scale) up through `root + 490`.
* `guard`: both satisfy drum geometry constraints (temporality,
  radial positivity and graph barrier estimates) in the wedge.
* Exact matching for `preg`: clip on wedge (germs off-axis),
  template on cavity (germs); also template in a quiet region
  behind the low graph or very close to the angular axis,
  including at the shaft itself.
* Accuracy improves on cavity. Template is fairly close to the station
  metric (`low`), but *K-power* close in the cavity (`cavity_low`);
  there also the wave residual (base settings) is K-power small
  all the way through very high orders. -/
structure Raw [Epoch] : Prop where
  per_t : Ev (Periodic pretop Δ)
  per_g : Ev (Periodic preg Δ)
  band : (View.of K (work 80)).Band (root+490) (1.7*p) 0 pretop
  reg {x : ℋ (X 4)} : Ev (x ∈ work 80) → UCAt ⊤ preg x
  high : (View.of rimDeltaJump.scale (work 80)).Low (root+490) (0.02*α) pretop
  low : (View.of rimDeltaJump.scale (work 80)).Low 130 (-5) (pretop - station.g .inner)
  guard : Ev (∀ r ∈ Icc (0.1 : ℝ) 80,
    let D := play chart r
    D.Guards (pullMetric chart (tensor pretop)) D.wedge ∧
    D.Guards (pullMetric chart (tensor preg)) D.wedge)
  wedge_eq : Ev (EqOn preg gClip (wedge 80))
  punct : Ev (∀ x ∈ Wpunct 80, preg =ᶠ[𝓝 x] gClip)
  match_cavity : Ev (∀ r ∈ Icc (0.1 : ℝ) 80, ∀ x ∈ work r \ wedge r,
    preg =ᶠ[𝓝 x] pretop)
  quiet : Ev (∀ r ∈ Icc (0.1 : ℝ) 80,
    let D := play chart r
    ∀ y ∈ D.wedge, ‖D.rel y‖ ≤ rimDelta ^ (0.4 * α) →
      D.v y ≤ D.lo (D.θ y) ∨ D.ρ y ≤ K.val ^ (-1.8 * p) →
      preg =ᶠ[𝓝 (chart y)] pretop)
  cavity_low (r : ℋ ℝ) : Ev (r ∈ Icc 0.1 80) →
    (View.of K (work r \ wedge r)).Low (root / 4) (-0.40*a)
      (pretop - station.g .inner)
  cavity_error (r : ℋ ℝ) : Ev (r ∈ Icc 0.1 80) →
    (View.of K (work r \ wedge r)).Low (root+480) (-0.40*a)
      ((station.law .inner).base.F pretop)
  close : (View.of K (work 80)).Bd (-0.40*a) (preg - station.g .inner)

end Fill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
