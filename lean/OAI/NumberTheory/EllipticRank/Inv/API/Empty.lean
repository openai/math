module

public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace Bundle

variable {g : Grid} {C : Catalog g} {α : Shape g} {P : Ports}

/-- Adjoin an empty image. -/
@[implicit_reducible] def stub (a : Bundle C α) : Bundle C (α.prod (.empty g)) :=
  a.turn {
    toFun x := (x,0)
    invFun x := x.1
    left_inv _ := rfl
    right_inv _ := Prod.ext rfl (funext fun i => Empty.elim i)
    map_add' _ _ := Prod.ext rfl (zero_add _).symm
    map_smul' _ _ := Prod.ext rfl (smul_zero _).symm }

@[slot_simp] theorem l_stub (a : Bundle C α) : a.stub.l = a.l := rfl

theorem proj_empty (b : Bundle C (α.prod (.empty g))) (d : ℝ) :
    (b.proj (P := P) 0 d).Same (.noop b.ctx) :=
  Block.Same.tap_noop (c := b.ctx) d (fun v t => (v t).2) (fun _ _ => funext fun _ => funext fun i => Empty.elim i)

theorem minusK_stub (a b : Bundle C α) :
    (a.stub.minusK (P := P) b).Same (a.diff b) := by
  let r : (a.stub.prod b).ctx.Reindex (a.prod b).ctx :=
    .trans (prodView ..) (.trans (.prod (turnView ..) (.refl _)) (prodView ..).symm)
  refine Block.Same.tap r 1 (fun v t => (v t).1 - ((v t).2,0))
    (fun v t => (v t).1 - (v t).2) ?_
  intro v w
  exact ⟨fun h => funext fun t => congrArg Prod.fst (congrFun h t),
    fun h => funext fun t => Prod.ext (congrFun h t) (funext fun i => Empty.elim i)⟩

end Bundle
end OAI.NumberTheory.EllipticRank.Gems
