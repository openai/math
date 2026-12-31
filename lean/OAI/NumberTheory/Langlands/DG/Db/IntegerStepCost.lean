module
public import OAI.NumberTheory.Langlands.DG.Db.IntegerRelay
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.PriceTrim

/-! Cost on arrows through step realization. -/

public section
namespace OAI.NumberTheory.Langlands.DG.Db
open Filter Topology
open scoped Ac

variable [Law] {I : Type} (U : UFrame I) (A : I → Ac.{0})
  [∀ i, Abel (A i)] [∀ i, QLinear (A i)] [∀ i, Measured (A i)]
  [Serre.Available.{0}] [U.CI] [BUP.Law]

theorem stepUp_cost (X Y) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    Tendsto (fun i ↦ (price (A i)).cost ((up (A i)).map (f i).cat)) U.f
      (𝓝 ((stepPrice U A).cost ((stepUp U A).map ((U.ranked A).map X Y f).cat))) := by
  rw [stepUp_map]
  apply ((step_match U A).toMatches.cost_now ((stepBend U A).liftMap X Y f)).congr'
  refine .of_forall fun i ↦ ?_
  dsimp only
  rw [(stepBend U A).eval_liftMap]
  rfl

end OAI.NumberTheory.Langlands.DG.Db
