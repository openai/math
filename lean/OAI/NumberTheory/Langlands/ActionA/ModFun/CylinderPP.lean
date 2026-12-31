module

public import OAI.NumberTheory.Langlands.ActionA.Cyl
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.OfCategory

/-!
# Tensor PP system of a module functor out of a regular action
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA.ModFun

universe u

open scoped Ac
variable {A D : Ac.{u}} [Tensor A] [Abel D]

noncomputable def tensorPP {T : ActionA D A} (F : ModFun (regular A) T)
    (he : ∀ a, (T.right a).Exact) : TensorPP F.toAF.pp.toRawPP where
  cyl a := F.cyl a
  cyl_top a := F.cyl_top a
  cyl_bot a := F.cyl_bot a
  cyl_sup a := F.cyl_sup (he a)
  cyl_inf a := F.cyl_inf (he a)
  cyl_map a := F.cyl_push (he a)
  cyl_pre a := F.cyl_pull (he a)
  cyl_nat := F.cyl_nat
  cyl_assoc P a b := F.cyl_assoc (he a) (he b) P
  cyl_unit := F.cyl_unit

end OAI.NumberTheory.Langlands.ActionA.ModFun
