module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameRealize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.Piston
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.Crank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Alignment.AlignmentPhase

/-! Proof of frame realization. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith JetLaw Qualify Filter

theorem frameRealize [PNT.PrimeTheorem] [GermExactAPI] [HighAPI]
    [HaveCanSpec] [EvalRank] [ETape.ReversalAPI] [KeeperAPI]
    (p : Jet.PhaseTheorem) : FrameRealize where
  choose {E B} _ _ _ _ _ y := by
    have u : (y.t.trivialLabel Unit).Phase B.P.scalarMotion :=
      y.turns.valid.trivial_phase Unit
    have j := (p y.turns.full u).slots
    obtain ⟨γ,_⟩ := (u.horizon.isHorizon u.motion.measurable).exists_return
      (Ultrafilter.of atTop) (Ultrafilter.of_le _) 1
    have k I w z : Keeper y.t I w (y.iris I w z) := by
      rw [←y.lid_iris]
      exact (y.track w).kept y.turns.valid rfl j γ I z
    intro G g t m b c f D d
    exact y.run (G := G) k (fun {_ _} x v {_ _} => x.phase v) d

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
