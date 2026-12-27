module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Pixel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Kit

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open P2

/-- Placement motion tests are the kits of approximate contraction
pixels, for every fixed tameness bound. -/
@[expose] public def pixelTasks (R : Realization) (A : Finset ℝ)
    (k : ℝ) (G : EdgeKit R.W.arch (Cab k)) : Prop :=
  0 ≤ k ∧ ∃ C, G = (Pixel.cast R A C k).kit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
