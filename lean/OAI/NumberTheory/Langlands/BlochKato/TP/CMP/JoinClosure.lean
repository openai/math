module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.JoinAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Amplify

/-! Closure for the join infrastructure. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

theorem joinAPI : JoinAPI := by
  exact {
    pad := Win.pad
    edge := Join.edge
    finite := by
      intro E h ι inst N P L pay M b pp _ g d
      exact Join.finite M pp g d
    amp := Join.amp
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
