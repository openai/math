module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.RectorClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider.Hangar

/-!
# Glider deployment

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

set_option backward.isDefEq.lazyProjDelta false

open Windrose Regional

theorem operable [Zenith] :
    ∀ᶠ t in season, AmberLaw t.W t.d → Glider.Serves t.W t.d := by
  have := Atrise.rectorAPI
  filter_upwards [yearReady, executed] with t y ex am
  exact Glider.serves am y ex.rUp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
