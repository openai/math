module

public import OAI.NumberTheory.Langlands.ContactSetup
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BoxLaws
public import OAI.NumberTheory.Langlands.CompactBasic

/-! Box laws on the projected stabilizers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open LocalLaw

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Existence of boxes at all Lie levels. -/
class ContactBoxes : Prop where
  exists_boxes (x : PlacePt K)
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (q : K →ₜ* G) :
    letI := x.setupOn q
    ∃ F : BoxFamily (x.DOn q), GoodBoxFamily F

end OAI.NumberTheory.Langlands.FundamentalCurve
