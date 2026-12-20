module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Service
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Pattern
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Freshness
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.PrintPower

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

public theorem theory
    [PatternTheory] [Carpet.Theory] [Carpet.RealizationTheory] [Coh.Freshness] :
    Theory where
  cast S h := by
    obtain ⟨U, P, D, pat⟩ := PatternTheory.produce S h
    obtain ⟨W, strict, metric, dense, trimmed, free, compat, ⟨p⟩⟩ := D.printExists S.pos
    obtain ⟨lin⟩ := p.hasLinear
    exact ⟨W, { free := free
                toTiltCompat := Coh.Freshness.tilt (.of_infinite p.place p.coprime) },
      lin, p.place, dense, trimmed, p.scaled, p.weight, p.coprime, p.supply pat⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
