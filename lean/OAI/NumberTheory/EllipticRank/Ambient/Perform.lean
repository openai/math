module

public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.EllipticRank.Ambient.Rehearsal
import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Schedule
import OAI.NumberTheory.EllipticRank.Ambient.Sections.Sections
import OAI.NumberTheory.EllipticRank.Ambient.Blues.Guard
import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.CastOff
import OAI.NumberTheory.RankCircuits.Rectangle.Install.Bind

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA

/-- Acquire raw stations with commitments. -/
public theorem perform [PrismAPI] [Spectrum.WAPI]
    (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) (mill : FQ.Delivery) :
    Delivered := by
  exact schedule geo gate host fees ready mill {
    regatta := regatta
    span z := z.span
    guard z := z.blues
    launch z := z.launch }

end OAI.NumberTheory.EllipticRank.Casting
