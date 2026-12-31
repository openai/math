module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Assembly
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Bridge

/-! # Integral wall theorem -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges

open ED ED.Torsion ED.Code

public theorem IntegralAPI.proved
    [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
    [PencilExtension.{0}] :
    IntegralAPI := by
  have := Box.palette
  exact integral_of_palette

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges
