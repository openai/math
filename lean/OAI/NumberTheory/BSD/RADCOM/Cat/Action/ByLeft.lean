module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EnoughFlat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.RegPP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Exact

/-!
# Tensoring a flat-valued functor

For a total exact map with flat values, `F.byLeft A h` post-tensors
on the left by A. This map is again exact. Here the target is abelian
right-exact tensor with enough flats.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} [D.Tensor] (F : C.Map D)

/-- Post-tensor a flat-valued map by A. -/
def byLeft (A : D.Ob) (_ : ∀ X, (F.ob X).Flat) : C.Map D :=
  A.tensorLeft.comp F

variable (A : D.Ob) (h : ∀ X, (F.ob X).Flat)

theorem dom_byLeft (X) : (F.byLeft A h).Dom X ↔ F.Dom X :=
  ⟨fun d => d.left, fun d => ⟨d, by wt⟩⟩

theorem ob_byLeft (X) : (F.byLeft A h).ob X = A * F.ob X := Eq.refl _
theorem arr_byLeft (f) : (F.byLeft A h).arr f = A.id * F.arr f := Eq.refl _

instance [F.Total] : (F.byLeft A h).Total := by unfold byLeft; infer_instance

variable [D.Ab] [D.RightExact] [D.EnoughFlat]

theorem exactOn_byLeft [F.ExactOn] : (F.byLeft A h).ExactOn where
  short s d e k :=
    (F.shortExact_arr s d.left e.left k.left).id_mul_of_flat_tgt (by rw [tgt_arr]; apply h) A

variable [C.Ab] [F.Total] [F.PP]

instance : (F.byLeft A h).PP := by
  have := F.exactOn_byLeft A h
  have := (F.byLeft A h).midExact_of_exactOn
  exact regPP _

theorem cut_byLeft [D.Rectangle] (U) :
    (F.byLeft A h).cut U = A.full * F.cut U := by
  induction U using Cut.induction_sup with
  | sup _ _ i j => rw [cut_sup, cut_sup, i, j, Cut.mul_sup_cut]
  | single X U u => rwₒ [← Ob.im_incl u, cut_im, cut_im, arr_byLeft, Arr.im_mul, Ob.im_id]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
