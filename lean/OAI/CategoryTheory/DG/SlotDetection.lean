import OAI.CategoryTheory.DG.SubstitutionSystem

/-!
Projections onto single slots detect equality of substitutions.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type*} [SubstitutionSystem C]

private theorem unique_slot_of_singleton_projection {x y : J} {p : x ⟶ y} (hp : Projects p)
    (i : Slot x) (e : live p = {i}) :
    Nonempty (Unique (Slot y)) := by
  obtain ⟨j, w⟩ := (e.symm ▸ (Set.mem_singleton i) : i ∈ live p)
  refine ⟨⟨⟨j⟩, fun k => ?_⟩⟩
  obtain ⟨s, w'⟩ := (HasProjections.proj_inert hp k).exists
  have hs : s = i := (Set.ext_iff.mp e s).mp ⟨_, w'⟩
  subst s
  exact Option.some.inj (w'.symm.trans w)

private theorem term_eq_of_projection {x y z : TermContext C} {f g : x ⟶ y} {p : y ⟶ z}
    (hp : Projects p) (e : f ≫ p = g ≫ p) (i) (hi : i ∈ live p) :
    f.term i = g.term i := by
  obtain ⟨r, _⟩ := hp
  rw [TermContext.pick_live] at hi
  obtain ⟨j, rfl⟩ := hi
  have h := congrArg (fun k => k.term j) e
  rwa [TermContext.term_comp, TermContext.term_comp, TermContext.pick_term,
    SubstitutionSystem.var_sub, SubstitutionSystem.var_sub] at h

theorem PreservesSlots.hom_ext_of_unaryProjections {F : J ⥤ TermContext C} (t : PreservesSlots F)
    {x : J} {z : TermContext C} {f g : z ⟶ F.obj x}
    (h : ∀ {y} (p : x ⟶ y), Projects p → Unique (Slot y) →
      f ≫ F.map p = g ≫ F.map p) :
    f = g := by
  obtain ⟨q, w⟩ := t.slots
  refine TermContext.hom_ext fun i => ?_
  obtain ⟨i, rfl⟩ := (q x).surjective i
  obtain ⟨y, p, hp, e⟩ := HasProjections.proj_exists x {i}
  obtain ⟨u⟩ := unique_slot_of_singleton_projection hp i e
  obtain ⟨j, hj⟩ := (show i ∈ live p by rw [e];rfl)
  refine term_eq_of_projection (t.projects hp) (h p hp u) _ ⟨q y j, ?_⟩
  rw [w, hj]
  rfl

theorem PreservesSlots.hom_ext_unary {F G : J ⥤ TermContext C} (t : PreservesSlots G)
    {f g : F ⟶ G} (h : ∀ x, Unique (Slot x) → f.app x = g.app x) :
    f = g := by
  refine NatTrans.ext (funext fun x => t.hom_ext_of_unaryProjections fun {y} p _ u => ?_)
  rw [← f.naturality p, ← g.naturality p, h y u]

end

end OAI.CategoryTheory.DG
