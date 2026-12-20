module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Power
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral

/-!
# The casting stage transports separation to neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G C03.Casting

class Casting : Prop where
  catSep {P : Type} {ν : P → ℝ} {W : Coh} [W.Strict] [W.C.Linear ℚ] [W.G.Linear ℚ]
    {S : Stage ν} {sh : P → ℝ → W.C.Ob → W.C.Ob} {d : ℕ → ℕ} :
    StageSep d S → Supply S sh → CatSep d W.N

end OAI.NumberTheory.BSD.RADCOM.Sep
