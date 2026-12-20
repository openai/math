module

public import OAI.NumberTheory.BSD.Cat.ScaleDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]

/-- Tensoring with this factor scales volume as expected. -/
def MaskVol (X : C.Obj) : Prop :=
  ∀ Y, (X ⊗ₒ Y).vol = X.vol * Y.vol

theorem maskVol [C.TensorVol] (X : C.Obj) : X.MaskVol := TensorVol.vol_tens X

variable {X Y Z : C.Obj}

namespace MaskVol

theorem vol_tens (h : X.MaskVol) (Y : C.Obj) :
    (X ⊗ₒ Y).vol = X.vol * Y.vol := h Y

theorem vol_tens' (h : Y.MaskVol) (X : C.Obj) :
    (X ⊗ₒ Y).vol = X.vol * Y.vol :=
  (X.braid Y).vol_eq.trans ((h X).trans (mul_comm ..))

theorem left (h : X.MaskVol) : X.tensLeft.Scales X.vol :=
  ⟨X.vol_nonneg, h⟩

theorem right (h : X.MaskVol) : X.tensRight.Scales X.vol :=
  ⟨X.vol_nonneg, fun Y => (Y.braid X).vol_eq.trans (h Y)⟩

theorem flat [C.Strict] (h : X.MaskVol) : X.Flat :=
  have := h.left.scaling
  X.tensLeft.exact_of_scaling

theorem unit (h : C.unit.vol = 1) : C.unit.MaskVol := fun X => by
  rw [X.unitLeft.vol_eq, h, one_mul]

theorem iso (h : X.MaskVol) (e : X ≅ₒ Y) : Y.MaskVol := fun Z => by
  rw [← (e.tens (.refl Z)).vol_eq, ← e.vol_eq, h.vol_tens]

theorem tens (hx : X.MaskVol) (hy : Y.MaskVol) : (X ⊗ₒ Y).MaskVol := fun Z => by
  rw [(X.assoc Y Z).vol_eq, hx.vol_tens, hy.vol_tens, hx.vol_tens, mul_assoc]

theorem prod (hx : X.MaskVol) (hy : Y.MaskVol) : (X ×ₒ Y).MaskVol := fun Z =>
  (Z.tensRight.prodIso X Y).vol_eq.trans <| by
    rw [vol_prod, vol_prod, add_mul]
    exact congrArg₂ (· + ·) (hx Z) (hy Z)

theorem pi {ι : Type} [Finite ι] {X : ι → C.Obj} (h : ∀ i, (X i).MaskVol) :
    (C.pi X).MaskVol := fun Z =>
  (Z.tensRight.piIso X).vol_eq.trans <| by
    let := Fintype.ofFinite ι
    rw [vol_pi, vol_pi, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => h i Z)

end MaskVol

variable [C.Strict]
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

omit [C.Tensor] in
private theorem short_aux (he : f.RExact g) (hv : Y.vol = X.vol + Z.vol) :
    f.Short g := by
  refine ⟨Hom.rk_eq_src.mp ?_, he⟩
  rw [Hom.rk_eq, he.exact.range, Hom.len_ker_eq_sub, Hom.rk_of_surjective he.surjective, hv,
    add_sub_cancel_right]

theorem Hom.Short.tens_id_mask (h : f.Short g)
    (hx : X.MaskVol) (hy : Y.MaskVol) (hz : Z.MaskVol) (W : C.Obj) :
    (f ⊗ₕ W.id).Short (g ⊗ₕ W.id) := by
  apply short_aux (h.rexact.tens_id W)
  rw [hx.vol_tens, hy.vol_tens, hz.vol_tens, h.vol, add_mul]

theorem Hom.Short.id_tens_mask (h : f.Short g)
    (hx : X.MaskVol) (hy : Y.MaskVol) (hz : Z.MaskVol) (W : C.Obj) :
    (W.id ⊗ₕ f).Short (W.id ⊗ₕ g) := by
  apply short_aux (h.rexact.id_tens W)
  rw [hx.vol_tens', hy.vol_tens', hz.vol_tens', h.vol, mul_add]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
