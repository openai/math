module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Tablet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Canvas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedStage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.MotionProjection

/-!
# Supplying Primer and its stage compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Studio

structure API : Prop where
  warranty
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K] {R : Rates K} [R.Valid] {D : Cadre K}
    (energy : ∀ {F}, Gentle F → wave F = ENNReal.ofReal (R.energy F))
    (eqp : D.Equipped R) :
    Warranty D R
  canvas
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {D : Cadre K} {P : Packets K} {L : D.Binding P} {R : Rates K}
    (h : L.Fixture R) (ready : L.fixed.stage.Ready) (p : ℕ) [Fact p.Prime] :
    Nonempty (Marquetry.Canvas L.fixed.stage p (tablet D p))

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
