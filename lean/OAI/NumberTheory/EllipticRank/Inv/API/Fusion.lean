module

public import OAI.NumberTheory.EllipticRank.Inv.Bank
public import OAI.NumberTheory.EllipticRank.Inv.API.Distribute

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace Bundle

variable {g : Grid} {C : Catalog g} {α : Shape g} {P : Ports}

variable {ι : Type} [Fintype ι]
variable {X K I : ι → Shape g} (a a' : ∀ j, Bundle C (X j))
variable (b : ∀ j, Bundle C ((K j).prod (I j))) (k : ∀ j, Bundle C (K j))

theorem diff_pi :
    (diff (P := P) (.pi a) (.pi a')).Same (.pi fun j => diff (a j) (a' j)) := by
  let c j := ((a j).prod (a' j)).ctx
  let r : ((pi a).prod (.pi a')).ctx.Reindex (.pi c) :=
    .trans (prodView ..) (.trans (.prod (piView a) (piView a'))
      (.trans (.distribute ..) (.pi fun _ => (prodView ..).symm)))
  let f (j) (v : (c j).Ω) := fun t => (v t).1 - (v t).2
  refine (Block.Same.tap r 1 (fun v t => (v t).1 - (v t).2) (fun v j => f j (v j)) ?_).trans
    (Block.Same.tap_pi 1 c f)
  intro v w
  exact ⟨fun h => funext fun j => funext fun t => congrFun (congrFun h t) j,
    fun h => funext fun t => funext fun j => congrFun (congrFun h j) t⟩

/-- Reindex fused context to array of contexts. -/
def fuseView : (fuse b).ctx.Reindex (.pi fun j => (b j).ctx) :=
  (turnView ..).trans (piView b)

theorem proj_fuse (d : ℝ) :
    ((fuse b).proj (P := P) 0 d).Same (.pi fun j => (b j).proj 0 d) := by
  let c j := (b j).ctx
  let f (j) (v : (c j).Ω) := fun t => (v t).2
  refine (Block.Same.tap (fuseView b) d (fun v t => (v t).2) (fun v j => f j (v j)) ?_).trans
    (Block.Same.tap_pi d c f)
  intro v w
  exact ⟨fun h => funext fun j => funext fun t => congrFun (congrFun h t) j,
    fun h => funext fun t => funext fun j => congrFun (congrFun h j) t⟩

theorem minusK_fuse :
    ((fuse b).minusK (P := P) (.pi k)).Same (.pi fun j => (b j).minusK (k j)) := by
  let c j := ((b j).prod (k j)).ctx
  let r : ((fuse b).prod (.pi k)).ctx.Reindex (.pi c) :=
    .trans (prodView ..) (.trans (.prod (fuseView b) (piView k))
      (.trans (.distribute ..) (.pi fun _ => (prodView ..).symm)))
  let f (j) (v : (c j).Ω) := fun t => (v t).1 - ((v t).2,0)
  refine (Block.Same.tap r 1 (fun v t => (v t).1 - ((v t).2,0)) (fun v j => f j (v j)) ?_).trans
    (Block.Same.tap_pi 1 c f)
  intro v w
  constructor
  · intro h
    exact funext fun j => funext fun t => Prod.ext
      (congrFun (congrArg Prod.fst (congrFun h t)) j)
      (congrFun (congrArg Prod.snd (congrFun h t)) j)
  · intro h
    exact funext fun t => Prod.ext
      (funext fun j => congrArg Prod.fst (congrFun (congrFun h j) t))
      (funext fun j => congrArg Prod.snd (congrFun (congrFun h j) t))

end Bundle
end OAI.NumberTheory.EllipticRank.Gems
