module

public import OAI.NumberTheory.Langlands.EquivBasic
public import OAI.NumberTheory.Langlands.AFBasic

/-! Equivalences preserve exactness and induce bijections on subobjects. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} [Abel C] [Abel D] {X : C}

namespace EquivA

variable (e : EquivA C D)

theorem exact : e.functor.Exact :=
  ((AF.Exact.id C).of_iso e.unit).of_seq e.symm.faithful

theorem pull_sub_sub (S : Sb X) :
    (e.unit.app X).hom.pull (e.inverse.sub (e.functor.sub S)) = S := by
  rw [← e.exact.seq_sub, e.unit.pull_sub, AF.id_sub]

def sub (X : C) : Sb X ≃o Sb (e.functor X) where
  toFun := e.functor.sub
  invFun T := (e.unit.app X).hom.pull (e.inverse.sub T)
  left_inv := e.pull_sub_sub
  right_inv _ :=
    e.symm.faithful.sub_injective
      ((e.unit.app X).hom_epic.pull_injective (e.pull_sub_sub _))
  map_rel_iff' := e.faithful.sub_le_sub

@[simp] theorem sub_apply (S : Sb X) : e.sub X S = e.functor.sub S := rfl

theorem sub_symm_apply (T : Sb (e.functor X)) :
    (e.sub X).symm T = (e.unit.app X).hom.pull (e.inverse.sub T) := rfl

end EquivA

namespace AF.IsEquiv

variable {F : AF C D}

theorem exact (h : F.IsEquiv) : F.Exact := h.equiv.exact

def sub (h : F.IsEquiv) (X : C) : Sb X ≃o Sb (F X) := h.equiv.sub X

@[simp] theorem sub_apply (h : F.IsEquiv) (S : Sb X) : h.sub X S = F.sub S := rfl

theorem sub_surjective (h : F.IsEquiv) : Function.Surjective (F.sub (X := X)) :=
  (h.sub X).surjective

end AF.IsEquiv

end OAI.NumberTheory.Langlands
