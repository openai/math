module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Detect

/-!
# Signal characters on shifts; Tate pairings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

theorem signal_tate (t : ℤ) :
    signal (-t + -t) (-t) = 6^(-t) := by
  unfold signal
  rw [add_sub_cancel_right, ← mul_zpow]
  norm_num

theorem op_signal_tate (V : Type) [AddCommGroup V] [Module ℂ V] (t) :
    (tate V t).op signal = ((6 : ℂ)^(-t)) • LinearMap.id := by
  rw [tate, op_spot, signal_tate]

theorem Good.op_signal_shift (h : H.Good) (p q) :
    (H.shift p q).op signal = signal (p+q) p • H.op signal := by
  rw [h.op_shift]
  apply h.ext_piece; intro n r x hx
  rw [LinearMap.smul_apply, h.on_piece _ hx, h.on_piece _ hx,
    signal_add, mul_comm, mul_smul]

theorem Good.op_signal_twist (h : H.Good) (t) :
    (H.twist t).op signal = ((6 : ℂ)^(-t)) • H.op signal := by
  rw [twist_eq, h.op_signal_shift, signal_tate]

theorem product_tate_iff {t} {u : V →ₗ[ℂ] X →ₗ[ℂ] ℂ} (k : K.Regular) :
    H.Product K (tate ℂ t) u ↔ H.Filtered (K.dual.twist t) u := by
  constructor
  · intro a
    constructor <;> intro i x hx <;> rw [twist, dual] <;>
      apply (Submodule.mem_dualAnnihilator ..).mpr <;> intro y hy
    · have r := a.w _ _ _ hx _ hy
      dsimp [tate, spot] at r
      rw [_root_.ite_eq_right (by omega)] at r
      exact r
    · have r := a.f _ _ _ hx _ hy
      dsimp [tate, spot] at r
      rw [_root_.ite_eq_right (by omega)] at r
      exact r
    · have r := a.g _ _ _ hx _ hy
      dsimp [tate, spot] at r
      rw [_root_.ite_eq_right (by omega)] at r
      exact r
  · intro a
    constructor <;> intro i j x hx y hy <;>
      dsimp [tate, spot] <;> split <;> try exact Submodule.mem_top
    · have r := a.w i hx
      dsimp [twist, dual] at r
      exact (Submodule.mem_bot ..).mpr (((Submodule.mem_dualAnnihilator ..).mp r)
        y (k.w_mono (by omega) hy))
    · have r := a.f i hx
      dsimp [twist, dual] at r
      exact (Submodule.mem_bot ..).mpr (((Submodule.mem_dualAnnihilator ..).mp r)
        y (k.f_anti (by omega) hy))
    · have r := a.g i hx
      dsimp [twist, dual] at r
      exact (Submodule.mem_bot ..).mpr (((Submodule.mem_dualAnnihilator ..).mp r)
        y (k.g_anti (by omega) hy))

theorem Product.reflects_tate {t} {u : V →ₗ[ℂ] X →ₗ[ℂ] ℂ}
    (a : H.Product K (tate ℂ t) u) (h : H.Good) (k : K.Good)
    (inj : Injective u) :
    H.Reflects (K.dual.twist t) u :=
  ((product_tate_iff k.toRegular).mp a).reflects h (k.dual.twist t) inj

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
