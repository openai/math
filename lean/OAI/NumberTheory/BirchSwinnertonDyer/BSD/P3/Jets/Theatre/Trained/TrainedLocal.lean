module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.LocalComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WidenComparison

/-! # Global comparison implies local comparison -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre

open BSD.P2 BSD.SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {K : ProCompletion C} {T : Theatre K}
variable {u : Factorial} {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Trained.local (h : T.Trained u) (A : Program ι)
    {F : Level} {z : Place F} {v : Place ℚ} (hz : z.below ℚ = v) :
    T.LocalComparison u A F z v := by
  exact h.localImpl A hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre
