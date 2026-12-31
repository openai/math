module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Capacities of subobjects
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

section

variable (R : Arith) {X Y : R.C} (w : ℝ)

variable [R.Coherent]

protected theorem capacity_range_of_monic {f : Mor X Y} (hf : f.Monic) :
    R.capacity w f.range.obj = R.capacity w X :=
  R.capacity_iso w (f.range.incl_monic.iso hf f.range.range_incl)

protected theorem capacity_push_of_monic {f : Mor X Y} (hf : f.Monic) (S : Sb X) :
    R.capacity w (f.push S).obj = R.capacity w S.obj := by
  simpa only [Mor.range_seq, Sb.range_incl] using R.capacity_range_of_monic w (S.incl_monic.seq hf)

protected theorem capacity_tRight [IsBundle Y] (S : Sb X) :
    R.capacity w ((tRight Y).sub S).obj = R.capacity w (S.obj ⊗ₒ Y) :=
  R.capacity_range_of_monic w ((R.exact_right Y).map_monic S.incl_monic)

protected theorem capacity_tLeft [IsBundle X] (S : Sb Y) :
    R.capacity w ((tLeft X).sub S).obj = R.capacity w (X ⊗ₒ S.obj) :=
  R.capacity_range_of_monic w ((R.exact_left X).map_monic S.incl_monic)

end

variable (R : Arith) {X : R.C}

theorem capacity_obj_le {w c : ℝ} {S : Sb X}
    (h : ∀ T : Sb X, T ≤ S → R.chi w T.obj ≤ c) :
    R.capacity w S.obj ≤ c :=
  R.capacity_le fun U ↦ by
    rw [← R.chi_push_of_monic w S.incl_monic]
    exact h _ (by simpa using S.incl.push_le_range U)

variable [R.Coherent]

theorem chi_le_capacity_obj (w : ℝ) {S T : Sb X} (h : T ≤ S) :
    R.chi w T.obj ≤ R.capacity w S.obj :=
  R.monic_le_capacity w (Sb.ofLE_monic h)

theorem capacity_top (w : ℝ) (X : R.C) : R.capacity w (⊤ : Sb X).obj = R.capacity w X :=
  le_antisymm (R.capacity_obj_le fun U _ ↦ R.sb_le_capacity w U)
    (R.capacity_le fun _ ↦ R.chi_le_capacity_obj w le_top)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
