module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Vanishing of diffusion

Input to Paper 2 `fc:contact:diffusion`: for a full phase system over
an ambient category, the Lie wave for its prime motion has no quadratic
part. No cofinite requirement beyond the hypotheses of such a system.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class DiffusionTheory : Prop where
  pureJump
    {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {l : t.Label G} {m : PrimeMotion P G} {W : LieWave G}
    (hphase : l.Phase m) (hfull : t.Full)
    (hw : IsLieWave m.retainedᶜ m.law W) :
    W.PureJump

end OAI.NumberTheory.Langlands.FundamentalCurve
