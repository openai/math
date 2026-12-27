module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Input.Mint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

variable {A : Arith.{u}} {F : Level}

theorem Input.exists_fits (i : Input A F) : ∃ d, Fits i d := by
  exact i.mint

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
