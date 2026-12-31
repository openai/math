module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactAssembly
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica.ReplicaPassage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem ContactTheory.fuse [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}]
    [Jet.SetupAPI] [SlotsAPI] [HaveTiltTrick] [HaveTapeSource] [FocusSlopeAPI]
    [Jet.DegreeAPI] [KernelAPI] [RectangleTheory] [DiffusionTheory]
    [LimitsAPI] [DiagonalAPI] [DeviationAPI] [DescentAPI]
    [BaseDescentAPI] [BaseFormCompleteAPI]
    (slope : ∀ R, SlopeTensor R) : ContactTheory where
  contactLaw {B} _ _ _ _ _ _ _ _ h := by
    let := slope B.R
    let := TotalOnKit.proved B.R
    let := B.formComplete
    exact h.contact (Replica.fill B.descentScope)

end OAI.NumberTheory.Langlands.FundamentalCurve
