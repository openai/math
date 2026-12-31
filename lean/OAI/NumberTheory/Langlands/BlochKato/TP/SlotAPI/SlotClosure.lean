module

public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotAPI.SlotAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.SlotProof
import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure

/-!
# Slot closure under ED inputs
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion ED.Code

theorem SlotAPI.proved [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [InfiniteLaws] [Edges.IntegralAPI] : SlotAPI := by
  have := RadAPI.proved
  have := SeamAPI.proved
  exact proveSlot

end OAI.NumberTheory.Langlands.BlochKato.TP
