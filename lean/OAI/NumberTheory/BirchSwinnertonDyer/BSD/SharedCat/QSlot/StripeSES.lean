module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Stripe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# Stripe exactness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] {F : T ⥤ C} {x y : T}
variable {ps qs rs : List (Cut T)} {p q : Cut T}

section
variable [Preadditive C] [HasCokernels C]

theorem Stamp.step (h : Stamp x ps y qs) : Step F x ps y qs := by
  refine ⟨sub_nonneg.mpr h.le,fun p hp => ?_⟩
  obtain ⟨q,hq,e⟩ := h.covers _ hp
  exact (killed F hq).mono e

theorem Step.sub (h : ps ⊆ qs) : Step F x ps x qs :=
  (Stamp.sub h le_rfl).step

theorem π_cons' (F : T ⥤ C) (p : Cut T) (ps : List (Cut T)) (x) :
    (π F (p::ps)).app x = (π F ps).app x ≫ (π (QSlot F ps) [p]).app x := by
  change _ = (π F ps).app x ≫ 𝟙 _ ≫ _
  rw [Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false

theorem Step.hom_eq_cut (h : Step F y ps y (p::ps)) :
    h.hom = (π (QSlot F ps) [p]).app y := by
  rw [← cancel_epi ((π F ps).app y), h.hom_eq_res, π_res_app, π_cons']

theorem Step.hom_eq_tail (h : Step F x (p::ps) y ((p+q)::ps)) (e : x + q ≤ y) :
    h.hom = (tail (QSlot F ps) p q).app x y e := by
  rw [← cancel_epi ((π F (p::ps)).app x), h.π_hom,
    π_cons' F p, Category.assoc, π_tailTo, (π ..).naturality, π_cons', Category.assoc]
  rfl

theorem Step.hom_eq_shrink (h : Step F y (p::ps) y (q::ps)) (l : q ≤ p) :
    h.hom = (shrink (QSlot F ps) l).app y := by
  rw [← cancel_epi ((π F (p::ps)).app y), h.hom_eq_res, π_res_app,
    π_cons' F p, Category.assoc, π_res_app, π_cons']

@[simps]
def Step.reorder (F : T ⥤ C) (x : T) (e : ps.Perm qs) :
    (QSlot F ps).obj x ≅ (QSlot F qs).obj x where
  hom := (sub e.subset).hom
  inv := (sub e.symm.subset).hom

end

variable [Abelian C]
open scoped Cut

theorem Stripe.ses (h : Stripe x y ps qs rs) (reg : Regular F rs) :
    IsSES (h.fst.step (F:=F)).hom h.snd.step.hom := by
  induction h with
  | @cut s p e =>
    obtain rfl : x = y - p := eq_sub_iff_add_eq.mpr e
    rw [Step.hom_eq_map, Step.hom_eq_cut]
    exact reg.head.ses_app y
  | @tail s p q r e he =>
    subst r
    rw [Step.hom_eq_tail _ e.le, Step.hom_eq_shrink _ le_add_self]
    exact reg.head.ses_tail_shrink_app p e.le e.ge
  | perm _ ha hb hc ih =>
    exact (ih (reg.subperm hc.subperm)).of_iso (Step.reorder F x ha)
      (Step.reorder F y hb) (Step.reorder F y hc) (by simp) (by simp)

end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
