module

public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Ctx.Reindex

variable [Fintype ι]

def distribute (c d : ι → Ctx α) :
    ((Ctx.pi c).prod (Ctx.pi d)).Reindex (.pi fun i => (c i).prod (d i)) where
  a := {
    toFun
      | .inl ⟨i,j⟩ => ⟨i,.inl j⟩
      | .inr ⟨i,j⟩ => ⟨i,.inr j⟩
    invFun
      | ⟨i,.inl j⟩ => .inl ⟨i,j⟩
      | ⟨i,.inr j⟩ => .inr ⟨i,j⟩
    left_inv := by rintro (_|_) <;> rfl
    right_inv := by rintro ⟨_,(_|_)⟩ <;> rfl }
  b := {
    toFun x i := (x.1 i,x.2 i)
    invFun x := (fun i => (x i).1, fun i => (x i).2)
    left_inv _ := rfl, right_inv _ := rfl }
  ha := by rintro (_|_) <;> rfl
  hb := by rintro (_|_) x <;> rfl

def mapPi (ρ : Rename α β) (c : ι → Ctx α) :
    (ρ.ctx (.pi c)).Reindex (.pi fun i => ρ.ctx (c i)) where
  a := Equiv.refl (Σ i, (c i).I)
  b := Equiv.refl (∀ i, (c i).Ω)
  ha _ := rfl
  hb _ _ := rfl

end Ctx.Reindex

end OAI.NumberTheory.EllipticRank.Gems
