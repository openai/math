module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SingleCore

/-!
# Unary wire in the scalar matrix system
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open SharedCat P3

variable (R : Realization) [R.World]

/-- Saturated operator on a unary wire. -/
public abbrev OSat (x : ℝ) (d : Pole) :=
  Sat (R.sWire x) (R.sWire x) d

/-- Comparison from the unary wire to the scalar sections
on one physical axis. -/
public noncomputable def singleTxn (x : ℝ) :
    Through (reps _) (TMap.ofHom (Twist.unaryHom ()))
      (R.sWire x) (R.frame.mat (.single x)) := by
  exact R.soloTxn x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
