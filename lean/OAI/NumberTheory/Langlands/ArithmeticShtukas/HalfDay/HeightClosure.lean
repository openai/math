module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Height.Reaches
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Height.RiseUp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.RegionalClosure

/-!
# Mixer stationed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications
open _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem height : ∀ᶠ t in season, Height.Reaches t.W t.d t.r := by
  filter_upwards [amberLaw, executed] with t A e
  exact Height.reaches _ _ _ A e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
