module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.StudioClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure

/-!
# Pulse station supply (wiring)
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications

attribute [local instance] ShellProof.playedAPI Digit.shellAPI

theorem Studio.proved : Studio := by
  exact studioFull

theorem Panel.proved : Panel := by
  exact panelFull

theorem FoldAPI.proved (p : ℕ) [Fact p.Prime] : FoldAPI p := by
  exact foldFull p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
