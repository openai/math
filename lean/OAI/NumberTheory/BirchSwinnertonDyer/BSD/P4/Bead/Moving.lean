module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Moving


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 Realization P3 _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {U : C.R.sat.C} {A : Finset ℝ}
  (V : Primary) (t : Mask.Test C.R A U) (x : C.model.axes)

theorem movesD (hx : realAxis x ∈ A) : MovesD V t x := by
  exact Moving.movesD V t x hx

theorem movesN (hx : realAxis x ∈ A) : MovesN V t x := by
  exact Moving.movesN V t x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
