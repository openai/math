module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.BiteCost
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-!
# Fold calculus, relative only to the digit shell calculus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse



theorem foldFull (p : ℕ) [Fact p.Prime] [Digit.ShellAPI] : FoldAPI p := by
  let := Fr.api p
  exact foldAPI (by intros; infer_instance)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
