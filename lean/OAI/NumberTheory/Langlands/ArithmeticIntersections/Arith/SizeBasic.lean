module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Torsion size basics
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {l : R.C → ℝ}
variable {X Y Z : R.C}

namespace IsTorsionSize

variable (h : IsTorsionSize l)
include h

theorem le_of_monic [IsTorsion Y] {f : Mor X Y} (hf : f.Monic) : l X ≤ l Y := by
  rw [h.add ⟨hf, f.exact_range, f.range.proj_epic⟩]
  exact le_add_of_nonneg_right (h.nonneg _)

theorem le_of_epic [IsTorsion X] {f : Mor X Y} (hf : f.Epic) : l Y ≤ l X := by
  rw [h.add ⟨f.ker.incl_monic, f.exact_ker, hf⟩]
  exact le_add_of_nonneg_left (h.nonneg _)

theorem iso [IsTorsion X] (e : IsoA X Y) : l X = l Y := by
  have : IsTorsion Y := IsTorsion.of_iso e.symm
  exact le_antisymm (h.le_of_monic e.hom_monic) (h.le_of_epic e.hom_epic)

theorem tensor_left (X T : R.C) [IsBundle X] [IsTorsion T] :
    l (X ⊗ₒ T) = R.rk X * l T :=
  h.tensor (Bundle.of X) T

theorem tensor_right (T X : R.C) [IsBundle X] [IsTorsion T] :
    l (T ⊗ₒ X) = R.rk X * l T := by
  rw [h.iso (tBraid ..), h.tensor_left]

theorem zero : l 0 = 0 := by
  have hz := R.isZero_bundle_torsion (X := (0 : R.C) ⊗ₒ (0 : R.C))
  rw [← h.iso hz.isoZero, h.tensor_left]
  simp

theorem of_isZero (hz : IsZeroA X) : l X = 0 := by
  have := IsTorsion.of_isZero hz
  rw [h.iso hz.isoZero, h.zero]

end IsTorsionSize
theorem IsTorsionSize.sub {r : R.C → ℝ} (hl : IsTorsionSize l) (hr : IsTorsionSize r)
    (h : ∀ X [IsTorsion X], r X ≤ l X) : IsTorsionSize (l - r) where
  nonneg X _ := sub_nonneg.mpr (h X)
  add s := by
    simp only [Pi.sub_apply]
    rw [hl.add s, hr.add s, add_sub_add_comm]
  tensor A X _ := by simp only [Pi.sub_apply, hl.tensor, hr.tensor, mul_sub]

namespace IsBoundedSize

theorem degree (R : Arith) : IsBoundedSize R.deg where
  nonneg := R.deg_nonneg
  add h := R.deg_exact h
  tensor A X _ := by
    rw [R.deg_tensor, IsTorsion.rk_eq X, mul_zero, add_zero]
    exact congrArg (· * R.deg X) (R.rank_iso A.iso)
  le_deg _ _ := le_rfl

theorem sub {r : R.C → ℝ} (hl : IsBoundedSize l) (hr : IsTorsionSize r)
    (h : ∀ X [IsTorsion X], r X ≤ l X) : IsBoundedSize (l - r) where
  toIsTorsionSize := hl.toIsTorsionSize.sub hr h
  le_deg X _ := le_trans (sub_le_self _ (hr.nonneg X)) (hl.le_deg X)

theorem compl (h : IsBoundedSize l) : IsBoundedSize (R.deg - l) :=
  (degree R).sub h.toIsTorsionSize h.le_deg

end IsBoundedSize

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
