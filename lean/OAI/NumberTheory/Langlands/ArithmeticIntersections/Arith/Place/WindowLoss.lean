module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Degree bound on reductions at coprime places
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

private theorem peel (X : R.C) {v w : R.Place} (h : v.Coprime w) (a b c d : ℝ) :
    R.deg (w.reduce c d X) ≤ R.deg (w.reduce c d (v.proj a b X).ker.obj) := by
  have iso : IsoA (w.reduce c d (v.shift b X)) (v.shift b (w.reduce c d X)) :=
    (tAssoc _ _ _).trans (((IsoA.refl _).tensor (tBraid _ _)).trans (tAssoc _ _ _).symm)
  have hz : IsZeroA (w.reduce c d (v.reduce a b X)) :=
    ((tLeft X).map_isZero (h a b c d)).of_iso (tAssoc _ _ _)
  have he := (w.reduce_rightExact c d (v.proj a b X).exact_ker (v.proj_epic a b X)).1
  have hep := he.epic_iff.mpr (hz.eq_to _)
  have seq := R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, hep⟩
  rw [seq, R.deg_iso iso, v.deg_shift, IsTorsion.rk_eq, zero_mul, add_zero]
  exact le_add_of_nonneg_left (R.deg_nonneg _)

private theorem proj_deg (v : R.Place) (a b : ℝ) (X : R.C) [IsTorsion X] :
    R.deg (v.reduce a b X) + R.deg (v.proj a b X).ker.obj = R.deg X := by
  rw [add_comm, ← R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, v.proj_epic a b X⟩,
    deg_shift, IsTorsion.rk_eq, zero_mul, add_zero]

theorem add_deg_reduce_le {v w : R.Place} (h : v.Coprime w)
    (a b c d : ℝ) (X : R.C) [IsTorsion X] :
    R.deg (v.reduce a b X) + R.deg (w.reduce c d X) ≤ R.deg X := by
  refine le_trans (add_le_add le_rfl ((peel X h a b c d).trans ?_)) (proj_deg v a b X).le
  exact (le_add_of_nonneg_right (R.deg_nonneg _)).trans_eq (proj_deg w c d _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
