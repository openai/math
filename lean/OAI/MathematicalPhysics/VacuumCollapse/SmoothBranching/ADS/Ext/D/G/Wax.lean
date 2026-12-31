module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency

/-!
# Local multipliers for transition wave weather

This is a criterion for fields that could enter the grammar as
stationary factors (no charges), including some related to light,
Jacobians and the polarization frames. They live in the long-wave
area and have generous widths. In particular we test with probes
significantly wider in angle variables than depth. Cf. ADS `dann`
on sensitivity of long-wave payments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section

open ZoomCalc
variable [Request] [Design] [Forecast] [Zoom]

/-- A probe in pocket coordinates. -/
structure Sea (i : Issue) (p : K → K4) : Prop where
  arc : Arc p
  pocket : Set.MapsTo p delta i.ann.pocketBand
  moves {t} : t ∈ delta → ∀ j,
    High ((if j = 2 then 1.01 else 0.6) * Depth.W i.y.x) (p t j - p 0 j)

/-- A multiplier. -/
structure Wax (i : Issue) (f : K4 → KC) : Prop where
  uniform : UniformZ (i.y.x * c 68) f
  support {x} : f x ≠ 0 → x ∈ i.area
  arc (p) : Sea i p → Arc (fun t => f (i.ann.pocketChart (p t)))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
