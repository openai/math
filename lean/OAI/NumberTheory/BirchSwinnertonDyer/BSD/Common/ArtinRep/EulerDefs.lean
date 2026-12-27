module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepArtinDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

/-- Artin L-function Euler data: arithmetic Frobenius on inertia invariants. -/
def euler {K : Type} [Field K] [NumberField K] [Places K] (A : ArtinRep K) :
    Euler (FPlace K) :=
  frobPoly false A.ρ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
