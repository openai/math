module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Offers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Last
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Supplies
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Edge


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

theorem offers_dual {R : Realization} [R.World] (M : Model R)
    (hp : Letter.plus Primary.tate ∈ M.alphabet) (F : M.toModelPlan.Forest) :
    ∃ g, 2 ≤ g ∧
      Germ.Offers R (F.plan M.toModelPlan).Allows (.minus Primary.tate) 0 g := by
  exact Response.offers_of_pair M.catalog F
      (fun e => Double.supplies M hp F.drill e.η e.η_pos)
      (fun e => Double.edgeSeeds M hp F.drill e e.v₀)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
