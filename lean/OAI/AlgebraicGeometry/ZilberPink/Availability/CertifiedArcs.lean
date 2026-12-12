module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcCertification
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneBound
import OAI.AlgebraicGeometry.ZilberPink.Availability.PairedSymbols
import OAI.AlgebraicGeometry.ZilberPink.Availability.SymbolOps
import OAI.AlgebraicGeometry.ZilberPink.Availability.LowPrecision
import OAI.AlgebraicGeometry.ZilberPink.Availability.LocalComparison

/-! ArcCertification performance. Credits throughout as in Prior. -/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open Nonstandard HodgeMetric Transport EstimateFamily

theorem certifyArcs [Tangent.Current] [Rules] (nearOrbit : DeligneBound) : ArcCertification := by
  eventually M =>
  intro _ _ S h
  refine ⟨‡Scale.Good.pick h,h.wetRadius,‡Scale.Good.pool h,
    ‡Scale.mill_rules h, ?_,?_⟩
  · intro _
    exact ‡localComparison S.twist
  intro n _ X d x j c
  refine ⟨‡Cert.reads c h, ‡(Cert.measured nearOrbit) c h, ?_, ‡Cert.sharp c h⟩
  intro p
  have := h.giant
  have a := ‡Cert.gauge_cost c h p
  rw [two_mul, Nat.cast_add]
  exact a.tens a.dual

end OAI.AlgebraicGeometry.ZilberPink.Availability
