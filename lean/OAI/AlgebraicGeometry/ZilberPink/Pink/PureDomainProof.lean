module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws
import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricFlags
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import OAI.AlgebraicGeometry.ZilberPink.Pink.PluckerLine
import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakGrowth
import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakGauge
import OAI.AlgebraicGeometry.ZilberPink.Pink.SeparatingSeries
import OAI.AlgebraicGeometry.ZilberPink.Pink.PureHecke
import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialCheck

/-!
# PureDomainLaws for pure seats

For explicit discussion of special subvarieties (independent of PureDomainLaws),
also importing SpecialCheck.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology Analytic

theorem pureDomainLaws : PureDomainLaws := by
  apply light_of_glow
  intro inst m p l s K k
  let v := l.venue s k
  obtain ⟨o⟩ := p.optic m.pt
  obtain ⟨L,h⟩ := Plucker.lamp l.stage fun _ hx => Hodge.Toric.defined_flag hx
  obtain ⟨a⟩ := o.sun l L h
  have : CManifold l.stage.D := m.manifold
  have i : Function.Injective l.stage.r :=
    fun _ _ e => Subtype.ext (Subtype.ext (Units.ext e))
  exact a.peak.glow (dust_int _ v.free i v.integral)
