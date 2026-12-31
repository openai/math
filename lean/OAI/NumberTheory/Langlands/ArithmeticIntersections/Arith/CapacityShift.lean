module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Capacity monotonicity and shift

Even if tensoring an injection of bundles by a coherent object loses
injectivity, capacity is monotone (by separating off torsion).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} (v : R.Place) (w : ℝ)

theorem Place.chi_shift (a : ℝ) (X : R.C) :
    R.chi w (v.shift a X) = R.chi (w + v.weight * a) X := by
  rw [chi, chi, v.deg_shift, v.rk_shift]
  ring

variable [R.Coherent]

theorem Place.capacity_shift (a : ℝ) (X : R.C) :
    R.capacity w (v.shift a X) = R.capacity (w + v.weight * a) X := by
  refine le_antisymm (R.capacity_le fun U ↦ ?_) (R.capacity_le fun U ↦ ?_)
  · have h := R.monic_le_capacity (w + v.weight * a)
      (((v.shift_exact (-a)).map_monic U.incl_monic).seq
        ((v.shiftCancel a).app X).hom_monic)
    simpa [v.chi_shift] using h
  · simpa [v.chi_shift] using
      R.monic_le_capacity w ((v.shift_exact a).map_monic U.incl_monic)

theorem Place.capacity_shift_tensor (a : ℝ) (X Y : R.C) :
    R.capacity w (v.shift a X ⊗ₒ Y) = R.capacity (w + v.weight * a) (X ⊗ₒ Y) :=
  calc
    _ = R.capacity w (Y ⊗ₒ v.shift a X) := R.capacity_iso _ (tBraid ..)
    _ = R.capacity w (v.shift a (Y ⊗ₒ X)) :=
      R.capacity_iso _ (tAssoc Y X (v.line a)).symm
    _ = R.capacity (w + v.weight * a) (Y ⊗ₒ X) := v.capacity_shift ..
    _ = _ := R.capacity_iso _ (tBraid ..)

variable (R)

theorem capacity_tensor_monic {X Y : R.C} [IsBundle X] [IsBundle Y]
    {f : Mor X Y} (hf : f.Monic) (Z : R.C) :
    R.capacity w (X ⊗ₒ Z) ≤ R.capacity w (Y ⊗ₒ Z) := by
  let S := R.tors Z
  have ses (A : R.C) [IsBundle A] : ShortExactA (A ◁ₐ S.incl) (A ◁ₐ S.proj) :=
    R.exact_left A S.short
  rw [R.capacity_torsion_short w (ses X),
      R.capacity_torsion_short w (ses Y),
      R.deg_tensor, R.deg_tensor, IsTorsion.rk_eq S.obj]
  have hr : R.rk X ≤ R.rk Y := by
    rw [R.rk_exact ⟨hf, f.exact_range, f.range.proj_epic⟩]
    exact le_add_of_nonneg_right (R.rk_nonneg _)
  apply add_le_add _ (R.capacity_monic w ((R.exact_right S.quot).map_monic hf))
  simpa using mul_le_mul_of_nonneg_right hr (R.deg_nonneg S.obj)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
