module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.GlowVista

/-!
# API assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Generic

variable [Division] [TorsionData] [TorsionLaws] [Phases] [PencilExtension.{0}]
  [HaveManyScalars] [HaveDiffuse] [Framed.FlatProductLaw]

/-- Unary test-rolling. -/
def Jewel : Prop :=
  ∀ [PriorAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]
    {R : Rates T.K} [R.Valid], TicketBook R →
  ∀ {d : Type} [Fintype d] {χ : Chime T.K d}, χ.Sound →
    ∀ {D : Desire T} (g : Glow D.q χ (Pole.width D.M)), g.Silvered

theorem assemble
    [Division.Laws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
    [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI]
    [FixedAPI] [BaseFormCompleteAPI] [HaveAtlas] [HaveEdgeGeometry]
    [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI]
    (r : Results) (h : Jewel) : API :=
  fun book _ _ _ hr hs => produce r book hr fun _ g => g.gild r (h book hs g)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
