module

public import OAI.NumberTheory.Langlands.Dusk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon

/-!
# Accreditation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications FieldSetup Wall AG AG.Space

namespace Dusk

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    {g : Config F} {l : g.setup.Scope p}
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [Orientation l.ground.k]
    [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
    [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
    [TileOrientation p.val l.ground.k g.n g.setup.Emb]
    [WTProgram (l.roster Unit)] [ChartChow l.ground.k]
    [HaveLocale]

/-- Accreditation of a chronicle to back creator wages. -/
structure Lit (k : Dusk g l) (r : Reservoir) : Prop where
  sponsors : k.Sponsors
  blue : k.Blue
  festival : k.flare.Festival r
  silver : k.flare.Silver k
  aperture : k.market.aperture = 1/4
  tells (T n h) : (k.latch T n h).Tells
  issues : g.Issues l k.made

end Dusk
end OAI.NumberTheory.Langlands.ArithmeticShtukas
