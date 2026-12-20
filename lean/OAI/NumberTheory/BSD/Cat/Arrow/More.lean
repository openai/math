module

public import OAI.NumberTheory.BSD.Cat.Arrow.Tensor
public import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Finite sums, tensors and arrow rank
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {C : Stage}

theorem rk_piMap {ι : Type} [Fintype ι] {A B : ι → C.Obj} (f : ∀ i, A i ⟶ₒ B i) :
    (piMap f).rk = ∑ i, (f i).rk := by
  simp only [rk_eq, Cut.piMap_range, Cut.len_pi]

variable [C.Tensor] [C.TensorVol] [C.Strict]
variable {X X' Y Y' : C.Obj} {f f' : X ⟶ₒ X'} {g g' : Y ⟶ₒ Y'}

theorem tens_eq_zero : f ⊗ₕ g = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← rk_eq_zero, rk_tens, mul_eq_zero, rk_eq_zero, rk_eq_zero]

theorem tens_ne_zero (hf : f ≠ 0) (hg : g ≠ 0) : f ⊗ₕ g ≠ 0 :=
  _root_.mt tens_eq_zero.mp (not_or.mpr ⟨hf,hg⟩)

theorem tens_left_inj (hg : g ≠ 0) (h : f ⊗ₕ g = f' ⊗ₕ g) : f = f' :=
  sub_eq_zero.mp ((tens_eq_zero.mp (by rw [sub_tens,h,sub_self])).resolve_right hg)

theorem tens_right_inj (hf : f ≠ 0) (h : f ⊗ₕ g = f ⊗ₕ g') : g = g' :=
  sub_eq_zero.mp ((tens_eq_zero.mp (by rw [tens_sub,h,sub_self])).resolve_left hf)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
