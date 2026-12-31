module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-!
Wires MotionKit.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

theorem motionKit : MotionKit := by
  exact
    { timing := Supply.standardLaw
      grow := themeGrow
      cable := cableKit
      book := Lab.BookLaw.proved
      price := Price.InitialAPI.proved
      split := Lab.splitLaw }

end OAI.NumberTheory.Langlands.ArithmeticShtukas
