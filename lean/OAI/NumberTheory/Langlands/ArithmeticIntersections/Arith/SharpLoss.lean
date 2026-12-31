module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Sharpness from concentration of loss
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v : R.Place} {X Y : R.C} [IsBundle X] [IsBundle Y] {f : Mor X Y}

namespace Place

theorem sharp_of_total (hf : f.Monic) (hr : R.rk X = R.rk Y)
    (h : v.total f.range.quot = R.deg f.range.quot) : v.Sharp f := by
  have m := R.exact.map_monic hf
  have i := m.isIso ((len_faithful _).epic_of_rk (((Langlands.len _).rk_monic m).trans hr))
  refine ⟨i, fun ε hε => ?_⟩
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup
    (show R.deg f.range.quot - ε < v.total f.range.quot by rw [h]; exact sub_lt_self _ hε)
  refine ⟨min (-t) 0, 0, min_le_right _ _, ?_⟩
  rw [R.deg_exact (seq_isogeny i), add_sub_cancel_left, v.kerDeg_reduce _ _ hr,
    ← sub_lt_iff_lt_add]
  rcases le_total (-t) 0 with l|l
  · rwa [min_eq_left l]
  · rw [R.deg_eq_zero_of (v.reduce_isZero l _)] at ht
    rwa [min_eq_right l, R.deg_eq_zero_of (v.reduce_isZero le_rfl _)]

end Place

namespace Bundle

/-- Sharpness of an induced quotient map. The loss on the target quotient
is assumed concentrated. -/
theorem LossAt.sharp {A : R.C} {B : R.Bundle}
    {g : Mor A B.obj} {K : B.Cut} {p : Mor A X} {q : Mor B.obj Y}
    (h : B.LossAt v g K) (hp : p.Epic) (hq : q.Epic) (hk : q.ker = B.sat K)
    (e : g ≫ₐ q = p ≫ₐ f) (hf : f.Monic) (hr : R.rk X = R.rk Y) :
    v.Sharp f := by
  have he : q.push g.range = f.range := by
    rw [← Mor.range_seq, e, Mor.range_seq, hp.range, Mor.push_top]
  have he' : (q ≫ₐ f.range.proj).ker = (g.range ⊔ B.sat K).proj.ker := by
    rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, ← he, Mor.pull_push, hk]
  let i : IsoA f.range.quot (B.qLoss g K) :=
    (hq.seq f.range.proj_epic).iso (Sb.proj_epic _) he'
  refine v.sharp_of_total hf hr ?_
  rw [R.deg_iso i, ← h]
  exact iSup_congr fun t => R.deg_iso ((v.reduce (-t) 0).iso i)

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
