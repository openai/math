module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Studio
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.PlaceTower.LensClosure

/-!
# Panel calculus, relative to PlayedAPI and digit shell
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse



theorem studioFull [Digit.ShellAPI] [_root_.OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI] : Studio := by
  exact studio inferInstance PlaceTower.lensAPI (fun p _ => foldFull p)

theorem panelFull [Digit.ShellAPI] [_root_.OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI] : Panel := by
  let := studioFull
  exact ⟨fun p _ => Fr.api p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
