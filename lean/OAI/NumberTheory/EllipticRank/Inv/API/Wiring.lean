module

public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace Bundle

variable {g : Grid} {C : Catalog g} {α β : Shape g} {P : Ports}

/-- Same keys up to order: get context reindexing acting by wiring labels. -/
theorem rewire (a : Bundle C α) (b : Bundle C β) (bag : a.l.bag = b.l.bag) :
    ∃ e : α.Iso β, ∃ r : a.ctx.Reindex b.ctx,
      ∀ (v : α.Label) j, r.b v j = e (v j) := by
  obtain ⟨s,h⟩ := (a.l.bag_eq_iff _).mp bag
  clear bag
  obtain ⟨@⟨I,inst,f⟩,x⟩ := a
  change I ≃ b.l.I at s
  have h : f = fun i => b.l.slot (s i) := funext h
  subst f
  let p := LinearEquiv.piCongrLeft g.𝕜 (fun i => (C.shape (b.l.slot i)).Sig) s
  let e : α.Iso β := (x.trans p).trans b.coords.symm
  have sub (v : α.Sig) : p.symm (b.coords (e v)) = x v := by
    change p.symm (b.coords (b.coords.symm (p (x v)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  refine ⟨e,⟨s,Equiv.arrowCongr (.refl _) e.toEquiv,fun _ => rfl,?_⟩,fun _ _ => rfl⟩
  intro i v
  change (fun j => x (v j) i) = (fun j => b.coords (e (v j)) (s i))
  exact funext fun j => congrFun (sub (v j)).symm i

/-- Redraw the difference test on any presentation of the reference bundle. -/
theorem relocate (a b : Bundle C α) (y : Bundle C β) (bag : b.l.bag = y.l.bag) :
    ∃ x : Bundle C β, x.l = a.l ∧ (diff (P := P) x y).Same (diff a b) := by
  obtain ⟨e,r,h⟩ := rewire y b bag.symm
  refine ⟨a.turn e.symm, rfl, (diff_tap ..).trans (Block.Same.trans
    (Block.Same.tap ((a.turnView e.symm).prod r) 1 (Delta β) (Delta α) ?_)
    (diff_tap ..).symm)⟩
  intro v w
  change β.Label × β.Label at v w
  change v.1 - v.2 = w.1 - w.2 ↔
    (fun j => e (v.1 j) - r.b v.2 j) = (fun j => e (w.1 j) - r.b w.2 j)
  simp only [funext_iff,Pi.sub_apply,h,← map_sub,e.injective.eq_iff]

end Bundle
end OAI.NumberTheory.EllipticRank.Gems
