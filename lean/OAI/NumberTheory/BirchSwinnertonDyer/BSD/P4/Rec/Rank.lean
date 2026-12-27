module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ThinSeq

/-! # Terminology: thinness of lanes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C]
  {T : TameSys C} {r : Regime}
open RankCat

abbrev mass (x : C) := ENNReal.ofReal (rk (𝟙 x))

abbrev Light (X : ℤ → RCat T r) :=
  ThinLanes mass (fun i => (X i).seq)

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
