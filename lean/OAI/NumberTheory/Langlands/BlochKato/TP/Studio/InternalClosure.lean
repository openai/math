module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rigging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StageAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.CompletionClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.FrameClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RectClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Regular
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StageClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Closure

/-!
# Default upstream closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


theorem rigging : Rigging := by
  exact {
    point := Point.completion
    bar := Bar.portal
    rect := haveRect
    raw := rawPortal
    grid := Grid.theory
    regularity := Fabric.regularityTheorem
    forest := Fabric.forestTheorem
  }

theorem stageDefault : StageAPI := by
  cases rigging
  exact stageAPI rigging.point

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
