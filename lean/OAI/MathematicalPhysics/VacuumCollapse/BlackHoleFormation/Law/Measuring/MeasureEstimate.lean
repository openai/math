module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration.BridgeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.MeasureVariants

/-!
# Deterministic measurement

First the boundedness conclusion and the band for visibility;
then (also using exact access to first arrivals) all variants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Measuring

set_option autoImplicit false

public section

open Physical

class API : Prop where
  result : ∃ U ∈ Backdrop.spinning, ∀ t : Team, t.OK → t.On U →
    ∀ y ∈ t.disk, Calibration.Segment t y →
      let l := t.line y
      l.Base →
      (∀ h ∈ Set.Ioo 0 (t.width y), l.Bounded h) ∧
      l.Band ∧
      (∀ h₀ T threshold (p : l.Patch), h₀ < t.width y →
        l.Exact h₀ T threshold → p.Valid → l.Regular ∧ l.Variants p)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Measuring
