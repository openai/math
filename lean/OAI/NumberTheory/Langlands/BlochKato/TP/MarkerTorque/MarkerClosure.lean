module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marker
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.MarkerStep
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.TorqueClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.IDClosure

/-!
# Marker torque closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem MarkerTorque.proved : MarkerTorque := by
  exact @Torch.marker_of Torch.KindleAPI.proved Torch.TorqueAPI.proved

end OAI.NumberTheory.Langlands.BlochKato.TP
