module

public import OAI.GroupTheory.Langlands.GC.GMod.Cochains

/-!
# Retracts on cohomology
-/

public section

namespace OAI.GroupTheory.Langlands.GC.GMod.Hom

variable {G : Type} [Group G] [TopologicalSpace G] {A B : GMod G}
  (f : Hom A B)

theorem ext (g : Hom A B) (h : ∀ x, f.f x = g.f x) : f = g := by
  cases f; cases g; cases AddMonoidHom.ext h; rfl

theorem retract_H (g : Hom B A) (h : Function.LeftInverse g.f f.f) (i) :
    Function.LeftInverse (g.H i) (f.H i) := by
  intro x
  rw [← comp_H, ext (g.comp f) (id A) h, id_H]

variable [DiscreteTopology B]

theorem exists_inv (h : Function.Bijective f.f) :
    ∃ g : Hom B A, Function.LeftInverse g.f f.f ∧ Function.LeftInverse f.f g.f := by
  let e := AddEquiv.ofBijective f.f h
  have l : ∀ x, f.f (e.symm.toAddMonoidHom x) = x := e.apply_symm_apply
  exact ⟨⟨e.symm.toAddMonoidHom,continuous_of_discreteTopology,
      fun g y ↦ h.injective (by rw [f.comm,l,l])⟩,
    e.symm_apply_apply,l⟩

theorem bijective_H (h : Function.Bijective f.f) (i) :
    Function.Bijective (f.H i) :=
  let ⟨g,hg,hg'⟩ := f.exists_inv h
  ⟨(f.retract_H g hg i).injective,(g.retract_H f hg' i).surjective⟩

end OAI.GroupTheory.Langlands.GC.GMod.Hom
