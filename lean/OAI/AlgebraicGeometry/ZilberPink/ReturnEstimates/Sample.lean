module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ExactLocus
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ConnectedChart
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorBound
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.IndexSet

/-!
# The horizontal graph sample
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period OAI.NumberTheory.Transcendence Groups Matrix Set

/-- The horizontal graph tuple in a sector marking. -/
def horizontal {i : FI} {ι : Type} (X : AffineSystem i) (π : i → ι) (j : X.patch)
    (v : X.n → ℂ) (x : ι → ℂ) : ι ⊕ X.n → ℂ :=
  Sum.elim x ((X.P j (x ∘ π))⁻¹.val *ᵥ v)

variable [M : World] [Arith M]
variable {i k : Ix}

abbrev SpaceMap (i k : Ix) := ★((i.α → ℂ) → (k.α → ℂ))

/-- A sample value at y of the graph b on S,
of poly cost, whose low locus contains the whole graph. -/
structure IsSample (u : ★ ℝ) (S : ★ (Set (i.α → ℂ))) (b : SpaceMap i k)
    (y : Space i) (byVal : Space k) : Prop where
  mem : ☆(y ∈ S)
  val : ☆(byVal = b y)
  poly : Pays (.poly u) byVal
  maps (r : Chart k) : Captures (.low u) r byVal → ☆(MapsTo b S (r.hull byVal))

/-- The graph costs poly at poly samples, also with bigger scale. -/
def SampleInput (u : ★ ℝ) (S : ★ (Set (i.α → ℂ))) (b : SpaceMap i k) : Prop :=
  ∀ u', u ≤ u' → ∀ y : Space i, ☆(y ∈ S) →
    Pays (.poly u') y → Pays (.poly u') ☆(b y)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
