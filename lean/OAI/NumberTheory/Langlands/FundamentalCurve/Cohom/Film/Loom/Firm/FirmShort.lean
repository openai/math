module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Loom.Firm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Loom.Bounds
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.ShortEverywhere
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Exactness of chart grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Loom

namespace Firm

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} {L : k.Loom d} (g : L.Firm) {X : H}
    [R.Coherent] [k.Ready]

omit [k.Ready] in
private theorem bot_tail (A : k.Node d) (Y) :
    Tendsto (fun n => R.capacity (A.span n) (⊥ : Sb Y).obj) atTop (𝓝 0) := by
  simpa only [chi_bot, sub_zero] using A.tail (⊥ : Sb Y).obj

theorem no_excess (S : Sb (i X)) :
    latch (L.diff.app (i X)) (L.F.sub S) ⊥ ≤
      (g.join.app (i X)).push (g.D.c.F.sub S) := by
  have h := ((g.D.loss S).add (bot_tail L.A (i X))).add (bot_tail L.B (i X))
  rw [add_zero,add_zero] at h
  rw [← L.C.c.F.sub_bot (X := i X)]
  refine (L.latch_veil S ⊥).gap_zero ((g.D.c.veil S).push (g.pose X)) h ?_
  have e : S.incl.push (aid _).ker = ⊥ := by simp
  filter_upwards [L.estimate e] with n hn
  rw [g.start] at hn
  erw [inf_eq_right.mpr (g.le S ⊥ n), (len H).sb_push_monic (g.monic X n)]
  exact (sub_le_sub hn le_rfl).trans (by apply le_of_eq; ring)


include g in
theorem epic (Y) : (L.diff.app Y).Epic := by
  have h : Tendsto (fun n => R.capacity (L.start n) Y - R.chi (L.start n) Y)
      atTop (𝓝 0) :=
    (g.D.tail Y).congr (fun n => by rw [g.start])
  have hz : IsZeroA (L.diff.app Y).range.quot :=
    (faithful H).eq_zero.mp (by simpa using L.cokernel_bound Y h)
  exact (L.diff.app Y).exact_range.epic_iff.mpr (hz.eq_to _)

theorem short (Y) :
    ShortExactA (g.join.app Y) (L.diff.app Y) := by
  refine short_everywhere g.D.c.exact L.exact L.C.c.exact _ _ k.dense ?_ Y
  intro X S
  refine ⟨?_,ExactA.iff_range.mpr (le_antisymm (Mor.range_le_ker_iff.mpr (g.zero _)) ?_),
    g.epic _⟩
  · apply Mor.Monic.of_seq (g := L.F.map S.incl)
    rw [← g.join.natural]
    exact (g.D.c.exact.map_monic S.incl_monic).seq ((g.pose X).monic (g.monic X))
  · apply (L.exact.map_monic S.incl_monic).push_le_push.mp
    rw [← push_image]
    exact (kernel_on_sub _ _).trans (g.no_excess S)

end Firm
end Loom
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
