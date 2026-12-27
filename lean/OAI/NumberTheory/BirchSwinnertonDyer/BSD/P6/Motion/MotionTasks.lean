module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.EdgeKit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Place

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.GridTasks


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open P2

/-- The tests on a given active set (names of axes). -/
public noncomputable def tasks (R : Realization) (A : Finset ℝ) :
    (t : ℝ) → EdgeKit R.W.arch (Cab t) → Prop := by
  exact pixelTasks R A

/-- The prescribed tests are those for some active set. -/
@[expose]
public def Mission (R : Realization) (test : (t : ℝ) → EdgeKit R.W.arch (Cab t) → Prop) : Prop :=
  ∃ A, test = tasks R A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
