module
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Rank multiplicativity under tensor products

Assume multiplicative volume, but not tensor flatness or strictness.
Right exactness suffices by computing ranks via cokernels.
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj HeckeWeil.AR

namespace Obj.Hom

variable {C : Stage} {X Y Z : C.Obj}

theorem RExact.rk_eq {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.RExact g) :
    f.rk = Y.vol - Z.vol := by
  rw [Hom.rk_eq, h.exact.range, len_ker_eq_sub, rk_of_surjective h.surjective]

theorem rk_comp_of_rk_eq_src (f : X ⟶ₒ Y) {g : Y ⟶ₒ Z} (hg : g.rk = Y.vol) :
    (g ∘ₒ f).rk = f.rk := by
  have h := le_rk_comp g f
  rw [hg, add_sub_cancel_left] at h
  exact le_antisymm (rk_comp_le_right g f) h

theorem rk_comp_of_rk_eq_tgt {f : X ⟶ₒ Y} (hf : f.rk = Y.vol) (g : Y ⟶ₒ Z) :
    (g ∘ₒ f).rk = g.rk := by
  have h := le_rk_comp g f
  rw [hf, add_sub_cancel_right] at h
  exact le_antisymm (rk_comp_le_left g f) h

end Obj.Hom

namespace Obj.Hom

variable {C : Stage} [C.Tensor] [C.TensorVol]
variable {X X' Y Y' : C.Obj}

theorem rk_id_tens (X : C.Obj) (g : Y ⟶ₒ Y') :
    (X.id ⊗ₕ g).rk = X.vol * g.rk :=
  X.scales_tensLeft.rank _

theorem rk_tens_id (f : X ⟶ₒ X') (Y : C.Obj) :
    (f ⊗ₕ Y.id).rk = f.rk * Y.vol := by
  rw [mul_comm]
  exact Y.scales_tensRight.rank _

@[simp] theorem rk_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (f ⊗ₕ g).rk = f.rk * g.rk := by
  have hi : (f.range.incl ⊗ₕ Y'.id).rk = (f.range.sub ⊗ₒ Y').vol := by
    rw [rk_tens_id, TensorVol.vol_tens, rk_of_injective f.range.incl_injective]
  have hp : (f.toRange ⊗ₕ Y.id).rk = (f.range.sub ⊗ₒ Y).vol := by
    rw [rk_tens_id, TensorVol.vol_tens, rk_of_surjective f.toRange_surjective]
  have e : f ⊗ₕ g =
      f.range.incl ⊗ₕ Y'.id ∘ₒ f.range.sub.id ⊗ₕ g ∘ₒ f.toRange ⊗ₕ Y.id := by
    rw [← tens_comp, ← tens_comp]
    rfl
  rw [e, rk_comp_of_rk_eq_src _ hi, rk_comp_of_rk_eq_tgt hp,
    rk_id_tens, Cut.vol_sub, rk_eq f]

end Obj.Hom
end OAI.NumberTheory.ShaFiniteness.Stage
