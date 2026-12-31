module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Euler test for exactness
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) {X Y Z : R.C}

theorem short_of_euler {f : Mor X Y} {g : Mor Y Z}
    (hf : f.Monic) (hg : g.Epic) (e : f ≫ₐ g = 0)
    (hr : R.rk Y = R.rk X + R.rk Z)
    (hd : R.deg Y ≤ R.deg X + R.deg Z) : ShortExactA f g := by
  have s : ShortExactA g.ker.incl g := ⟨g.ker.incl_monic, g.exact_ker, hg⟩
  refine ⟨hf, ExactA.iff_range.mpr (R.eq_of_le_of_deg (Mor.range_le_ker_iff.mpr e) ?_ ?_), hg⟩
  · rw [R.rk_range_of_monic hf]
    exact add_right_cancel (hr.symm.trans (R.rk_exact s))
  · rw [R.deg_range_of_monic hf]
    exact le_of_add_le_add_right ((R.deg_exact s).symm.trans_le hd)


theorem koszul_of_euler {O : R.C} {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {d : Mor Y Z}
    (ha : a.Monic) (span : c.range ⊔ d.range = ⊤)
    (comm : a ≫ₐ c = b ≫ₐ d)
    (hr : R.rk X + R.rk Y = R.rk O + R.rk Z)
    (hd : R.deg X + R.deg Y ≤ R.deg O + R.deg Z) :
    ShortExactA (bip.lift a b) (bip.desc c (-d)) :=
  R.short_of_euler
    (.of_seq (g := bip.fst) (by simpa))
    (Mor.epic_iff_range.mpr (by rwa [bip.range_desc, Mor.range_neg]))
    (by simp [bip.lift_desc, comm])
    ((R.rk_bip ..).trans hr)
    ((R.deg_bip ..).trans_le hd)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
