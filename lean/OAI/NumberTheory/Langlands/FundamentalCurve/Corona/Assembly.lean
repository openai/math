module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Orbit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Extend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Return

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]
open Extension Transform.Apogee



open WireSys

def Models : Prop :=
  ∀ {R : Arith} [Ambient R] {G : Type} [Group G]
    (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool), ∃ M, Valid D c M

variable [Division.Laws] [PencilExtension.{0}] [API] [HeightAPI]
variable [TapeMap.PhaseAPI] [TapeMap.CoreMapAPI] [OptimizationAPI]

variable [PlaceBridgeAPI] [LimitSpecAPI]
variable [LimitsAPI] [DiagonalAPI] [FormCompleteAPI]

variable [BasedLiftAPI true] [BasedLiftAPI false] [BasedUniqueAPI] [BasedTestAPI]

theorem conclusion (sc : SlotConclusion) (air : Air) (models : Models) :
    Conclusion := by
  intro G _ _ _ _ _ _ _ _ R _ P L t s l m hs ph full
  obtain ⟨S,Q,g,_,form,h⟩ := orbit air ph.tape.places
  obtain ⟨_,_,hi⟩ := extend sc hs ph full h form
  exact solar (dawn hs ph full) hi (models m.sample.D)

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
