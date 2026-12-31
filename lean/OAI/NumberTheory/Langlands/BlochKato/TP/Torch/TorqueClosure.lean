module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.TorqueAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Multiplicity
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Arch
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Pin
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Box
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Unlock
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Run
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

theorem torque_of_scene [SceneAPI] : TorqueAPI := by
  have : Turn.SourcesAPI := by
    refine Turn.sourcesAPI_of ?_
    intro μ fin _ C
    let := Fintype.ofFinite μ
    exact ⟨C.box_lock,C.divLock,C.archLock,C.finite_lock⟩
  exact Strokes.torque

theorem TorqueAPI.proved : TorqueAPI := by
  exact @torque_of_scene sceneAPI

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
