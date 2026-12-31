module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Radial
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Luminous
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Broadcast
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.CompletionClosure

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

theorem formation : Formation := by
  intro P _ _ _ _ _ he A l hs w
  obtain ⟨K⟩ := kit_nonempty he A w
  obtain ⟨S⟩ := Scene.nonempty Point.completion K hs
  exact ⟨{
    R := S.R
    E := S.E
    B := S.B
    excellent := ⟨S.radial, S.luminous, S.mass, S.negative⟩
    letter := fun t => S.stream (fun _ => t)
    singing := S.singing
    stream := S.stream
    stream_const := fun _ => rfl
    broadcasting := S.broadcasting }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
