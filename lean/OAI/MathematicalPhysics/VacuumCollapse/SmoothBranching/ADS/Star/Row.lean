module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectBox

/-!
# Singular seed: the AF sample and the persistent offer

Cf. ADk. `Leg` contains the asymptotically flat seed and the cap on
the folded data. We will exhibit the terminal cut there as a genuine
last cut of a completion (separate certificate).

`Row` is the sample together with its central core and persistent
option. The core will transfer to a singular experiment by insertion,
using the reply property of `Offer` and the fold leg for comparison
to the asymptotically flat terminal cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter

structure Leg where
  seed : AFSeed
  box : Box
  d : Data
  sec : sph 2 → ℝ

/-- Folded leg to use with a singular seed. The two data sets agree
outside the core. The box runs from folded data through null infinity;
its band includes the exit sheet entering at `sec`. -/
structure Leg.Valid (leg : Leg) (k : ℕ) : Prop where
  seed : leg.seed.Admissible
  box : leg.box.Fold k leg.d leg.sec
  radius : leg.seed.R ≤ leg.box.R
  sec (θ : sph 2) : leg.sec θ ∈ Ioo 0.08 0.125
  inner {x : V 3} (hx : tx 0 x ∈ leg.box.K) : 0.08 < rad x
  outer {x : V 3} (hx : 0.126 ≤ rad x) : leg.d x = leg.seed.d x

/-- Leg matched to a core. In the agreement disk we use the same mark.
Lengths are scaled by `mass⁻¹` from core (station) units to seed units.
The bottom of the box is within the readout margin. -/
structure Leg.Match (leg : Leg) (c : Core) (mass : ℝ) : Prop where
  pos : 0 < mass
  sec (θ : sph 2) : leg.sec θ = c.sec θ.1
  launch {x : V 3} (hx : rad x ≤ 0.2) : leg.seed.d x = c.d.scale mass⁻¹ x
  fold {x : V 3} (hx : rad x ≤ 0.2) : leg.d x = c.fold.scale mass⁻¹ x
  margin {x : V 3} (hx : tx 0 x ∈ leg.box.K) : c.sec x - c.b < rad x

structure Row extends Offer where
  leg : Leg
  mass : ℝ

/-- Row of precision `k`: comparison AF cap at that regularity,
core geometry at a spare order. -/
structure Row.Valid [CoreKit] (row : Row) (k : ℕ) : Prop
    extends row.toOffer.Valid (k + 50000) where
  leg : row.leg.Valid k
  sample_match : row.leg.Match row.sample row.mass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
