module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SharpBound
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspEstimate
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.BoundaryExistence
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SegmentDerivative
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MarkingExistence
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Cyclotomic
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Level
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Polarization

/-!
# The moving-cusp estimate
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

theorem rules : Rules where
  claims B := {
    nonempty := nonempty_nearbyMark B
    boundaryVariation b _ h := h.exists_boundaryVariation b
    leg_zero := leg_start B
    vine h _ g := h.vine_good g
    cyclo c := c.cyclo_eq
    pol c h _ ha := c.pol_rat _ (c.skew h) ha
    unit h := by
      obtain ⟨b⟩ := nonempty_nearbyMark B
      obtain ⟨c⟩ := h.exists_boundaryVariation b
      exact c.J_unit h
    leg_diff c := c.leg_derivative
    inertia b := b.inertia_map
    cuspEstimate := excellent_estimate
    precise h _ w m := BoundaryVariation.sharp _ (h.good m) w
    fd_fits := PeriodVariation.Good.fd_level
    fiber_fits := BoundaryVariation.fiber_level
  }

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
