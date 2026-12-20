module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-! # Tensor product of flags on independent rectangles -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Rect
open HeckeWeil.AR ShaFiniteness

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
variable (R : BSD.Rect L M P)

lemma embed_left : Embed (total M) R.left where
  nonneg := len_nonneg _
  top := map_top _
  mono := R.left_mono
  len_eq _ := (R.len_left _).trans (mul_comm ..)
  inf := map_inf _

lemma embed_right : Embed (total L) R.right :=
  R.swap.embed_left

def tensor (x : F L) (y : F M) : F P :=
  cadd (pushF R.left x) (pushF R.right y)

@[simp] lemma swap_tensor (y : F M) (x : F L) :
    R.swap.tensor y x = R.tensor x y :=
  cadd_comm ..

lemma tensor_zero (x : F L) : R.tensor x 0 = pushF R.left x := by
  have h : pushF R.right 0 = 0 :=
    Push.push_zero (X := F M) (Y := F P) R.embed_right.toPush
  rw [tensor, h, cadd_zero]

lemma zero_tensor (y : F M) : R.tensor 0 y = pushF R.right y :=
  by rw [← swap_tensor, tensor_zero]; rfl

end OAI.NumberTheory.BSD.Rect
