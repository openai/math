module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.URep.Pullback
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Pullback along surjections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace URep

theorem rep_comp (X : URep G) (f : H →ₜ* G) : (X.comp f).rep = X.rep.comp f := rfl

@[simp] theorem cl_comp (X : URep G) (f : H →ₜ* G) : (X.comp f).cl = X.cl.comp f :=
  Class.ext (FRep.cl_comp X.rep f.toMonoidHom)

theorem simple_comp_of_surjective (X : URep G) (f : H →ₜ* G) (hf : Surjective f) :
    (X.comp f).Simple ↔ X.Simple :=
  X.rep.simple_comp_iff (f := f.toMonoidHom) hf

theorem Class.simple_comp_of_surjective (x : Class G) (f : H →ₜ* G) (hf : Surjective f) :
    (x.comp f).Simple ↔ x.Simple := by
  rw [← x.urep_cl, ← cl_comp, simple_cl, simple_cl]
  exact x.urep.simple_comp_of_surjective _ hf

theorem Class.comp_injective (f : H →ₜ* G) (hf : Surjective f) :
    Injective (fun x : Class G ↦ x.comp f) :=
  fun _ _ h ↦ ext (FRep.Class.comp_injective (f := f.toMonoidHom) hf (congrArg Class.toClass h))

end URep

namespace UDual

variable (x : UDual G) (f : H →ₜ* G) (hf : Surjective f)

/-- Pullback along a surjection. -/
def comp : UDual H := ⟨x.val.comp f, (x.val.simple_comp_of_surjective f hf).mpr x.simple⟩

@[simp] theorem val_comp : (x.comp f hf).val = x.val.comp f := rfl

@[simp] theorem dim_comp : (x.comp f hf).dim = x.dim := x.val.dim_comp f

@[simp] theorem char_comp (a : H) : (x.comp f hf).char a = x.char (f a) :=
  x.val.char_comp f a

theorem rep_comp : (x.comp f hf).rep.Iso (x.rep.comp f) :=
  x.val.rep_comp f

theorem comp_injective : Injective (fun x : UDual G ↦ x.comp f hf) :=
  fun _ _ h ↦ ext (URep.Class.comp_injective f hf (congrArg val h))

end UDual
end OAI.NumberTheory.Langlands
