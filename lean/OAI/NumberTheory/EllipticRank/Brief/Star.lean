module
public import OAI.NumberTheory.EllipticRank.Brief.Def

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth
-- proofs adapted OAI.NumberTheory.RankCircuits.NSA.LegalRules
namespace Transfer.Prog
open Budget GermKit

variable {b : Budget}

theorem brief_empty : Brief b empty := .standard ..

theorem brief_push (Γ : Type u) (α : Γ → Type v) (A : Obj) (e : Env Γ) (x : A)
    (he : Brief b e) (hx : Brief b x) : Brief b (push Γ α A e x) := by
  apply Has.brief
  have eq : push Γ α A e x = Lift.map₂ (pushDyn α) e (ibox x) := by
    rw [push_impl, pushImpl, Lift.map₂, germEquiv_ibox]
  rw [eq,Lift.map₂_eq]
  exact he.has.map₂ _ hx

theorem brief_assumeProof (Γ : Type u) (P : Γ → Prop) (p : Prop) (e : Env Γ) (x : p)
    (he : Brief b e) : Brief b (assumeProof Γ P p e x) := by
  apply Has.brief
  rw [assumeProof_impl]
  change b.Has (Lift.map (assertDyn P) e)
  rw [Lift.map_eq]
  exact he.has.map _

theorem brief_readType (Γ : Type u) (F : Γ → Type v) (e : Env Γ) (he : Brief b e) :
    Brief b (readType Γ F e) := by
  apply Has.brief
  rw [readType_impl]
  change b.Has (Lift.map (fun γ => Option.elim γ PEmpty F) e)
  rw [Lift.map_eq]
  exact he.has.map (fun γ => Option.elim γ PEmpty F)

theorem brief_read (Γ : Type u) (α : Γ → Type v) (f : ∀ γ, α γ)
    (e : Env Γ) (A : Obj) (h : Fits Γ α f e A) (he : Brief b e) :
    Brief b (read Γ α f e A h) := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  have eq : ibox (read Γ α f e A h) = Lift.map g e := by
    apply (germEquiv _).injective
    rw [germEquiv_ibox, read_impl, readImpl, payload_fromPayload,
      Lift.map,Equiv.apply_symm_apply]
    rfl
  rw [Brief,eq,Lift.map_eq]
  exact he.has.map _

end Transfer.Prog

theorem Brief.standard₀ (b : Budget) (α : Type u) (x : α) :
    @Brief b (fixed α) (GermKit.U.standard x) := standard b x

theorem Brief.rewrite (b : Budget) (A : Obj) (x y : A) (h : x = y) (p : Brief b y) :
    Brief b x := h.symm ▸ p

-- opack: recover the payload by the parsed shadow and its captures.
open ShelfModel GermKit Transfer.Prog in
theorem Brief.rebuild (j : Stage) (b : Budget) (A : Obj.{u}) (x : A)
    (Γ : Type v) (e : Env Γ) (he : Brief b e)
    (α : Γ → Type u) (f : ∀ γ, α γ) (s : Sample → Γ)
    (h : Models j e s) (hx : Rep j x (fun i => f (s i))) : Brief b x := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  have eq : ibox x = Lift.map g e := by
    apply (germEquiv _).injective
    rw [germEquiv_ibox, Lift.map,Equiv.apply_symm_apply,hx,h]
    rfl
  rw [Brief,eq,Lift.map_eq]
  exact he.has.map g

theorem Budget.refl (b : Budget) : b ≤ b := le_rfl
theorem Budget.trans (a b c : Budget) (h : a ≤ b) (f : b ≤ c) : a ≤ c := le_trans h f
