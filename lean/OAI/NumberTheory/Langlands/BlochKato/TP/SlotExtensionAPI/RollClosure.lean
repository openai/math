module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.RollProof
import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure

/-!
# Slot extension closure under ED inputs
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion ED.Code

theorem SlotExtensionAPI.proved [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [InfiniteLaws] [Edges.IntegralAPI] : SlotExtensionAPI := by
  have := RadAPI.proved
  have := SeamAPI.proved
  exact proveRoll

end OAI.NumberTheory.Langlands.BlochKato.TP
