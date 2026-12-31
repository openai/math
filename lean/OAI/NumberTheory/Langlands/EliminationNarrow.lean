module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.GradeLaw
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Testing on narrow wires

We verify the narrow test hypothesis of the optimization criterion
for any pricing on a wire extension of arithmetic, assuming ordinary
slope bounds are preserved and old cuts have zero discrepancy.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Set MeasureTheory

namespace Slab

open Filter

/-- An estimate from bounds on each narrow slab, with no slope
boundedness hypothesis. -/
theorem nonpos_of_narrow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : EReal → ℝ} (C K : ℝ)
    (global : ∀ s : Slab, s.diff f ≤ C * μ.real s.bin)
    (narrow : ∀ ε : ℝ, 0 < ε → ∀ s : Slab, s.Narrow ε →
      s.diff f ≤ K * ε * μ.real s.bin)
    (s : Slab) : s.diff f ≤ 0 := by
  let S (r : ℝ) := {x : ℝ | r ≤ |x|}
  have tail : Tendsto (fun r => μ.real (S r)) atTop (nhds 0) := by
    have he : ⋂ r, S r = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx =>
        (lt_add_one |x|).not_ge (mem_iInter.mp hx _)
    have hs r : MeasurableSet (S r) := measurableSet_le measurable_const (by fun_prop)
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun r => (hs r).nullMeasurableSet)
      (fun _ _ le _ hx => le.trans hx) ⟨0, measure_ne_top _ _⟩
    rw [he, measure_empty] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have cmp (r : ℝ) (hr : 0 < r) (v : Slab) :
      v.diff f ≤ |K| * r⁻¹ * μ.real v.bin + |C| * (μ.restrict (S r)).real v.bin := by
    apply induction_fine (inv_pos.mpr hr) r _ _ v
    · rintro u (h|h)
      · refine (narrow _ (inv_pos.mpr hr) u h).trans ?_
        apply le_add_of_le_of_nonneg _ (mul_nonneg (abs_nonneg _) measureReal_nonneg)
        gcongr
        exact le_abs_self _
      · refine (global u).trans (le_add_of_nonneg_of_le ?_ ?_)
        · exact mul_nonneg (by positivity) measureReal_nonneg
        · rw [measureReal_restrict_apply u.measurableSet_bin,
            inter_eq_self_of_subset_left (show u.bin ⊆ S r from fun _ hx => h.le_abs hx)]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg
    · intro u v _ hu hv
      simp only [diff_concat, measureReal_concat, mul_add]
      linarith only [hu, hv]
  have lim := ((tendsto_inv_atTop_zero.const_mul |K|).mul_const (μ.real s.bin)).add
    (tail.const_mul |C|)
  rw [mul_zero, zero_mul, mul_zero, zero_add] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine (cmp r hr s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  rw [measureReal_restrict_apply s.measurableSet_bin]
  exact measureReal_mono inter_subset_right

end Slab

namespace WireSys

variable {C : Ac} [Tensor C] (W : WireSys C) {A X Y Z : C}

/-- At a range of zero discrepancy. -/
theorem discrepancy_restrict (p : W.pred A) (i : Mor X Y) (q : W.pred Y)
    (zero : W.discrepancy p (W.map i ⊤) = 0) :
    W.discrepancy p (q ⊓ W.map i ⊤) ≤ W.discrepancy p (W.pre i q) := by
  have h := W.discrepancy_exchange p i ⊤ (q ⊓ W.map i ⊤)
  rwa [W.discrepancy_top, zero_add, top_inf_eq, sup_eq_left.mpr inf_le_right,
    zero, add_zero, W.pre_inf, W.pre_map, sup_top_eq, inf_top_eq] at h

/-- If exact at `Y`, and the separating cut has zero discrepancy. -/
theorem discrepancy_split (p : W.pred A) (i : Mor X Y) (g : Mor Y Z)
    (ex : W.map i ⊤ = W.pre g ⊥) (zero : W.discrepancy p (W.map i ⊤) = 0)
    (q : W.pred Y) :
    W.discrepancy p q ≤ W.discrepancy p (W.pre i q) + W.discrepancy p (W.map g q) := by
  have h := W.discrepancy_exchange p g q ⊥
  rw [W.discrepancy_bot, add_zero, ← ex, sup_bot_eq] at h
  exact h.trans (add_le_add (W.discrepancy_restrict p i q zero) le_rfl)

end WireSys

namespace ArithmeticIntersections.Elim

open Arith

theorem narrowTest_of_arith
    {O : Arith} [Coherent O]
    {W : WireSys O.B} [W.Complete]
    {S : Symbols O.B} (P : Pricing S W)
    (e : (O.wireOver (TFun.id O.B)).Emb W)
    (zero : ∀ {X Y} (p : W.pred X) (q : Bundle.Cut Y),
      W.discrepancy p (e (X := Y) q) = 0)
    (narrow : ∀ (Y : O.B) (a b : ℝ), (Bundle.hn Y).InRange a b →
      ∃ y : S.sym Y, (P.degree y).hn.InRange a b) :
    NarrowTest P := by
  intro U X p K small B q hq
  change O.Bundle at B
  have mass (Y : O.B) : W.mass Y = Bundle.rank Y :=
    (e.mass_eq Y).symm.trans (WireSys.mass_ofCategory ..)
  let j (r : EReal) : Mor (B.high r).inB B.inB := B.highι r
  let f r := W.discrepancy p (W.pre (j r) q)
  have aux (s : Slab) :
      ∃ r : W.pred (B.grade s).inB, U.mem r ∧ s.diff f ≤ W.discrepancy p r := by
    let i : Mor (B.high s.b).inB (B.high s.a).inB := B.highMap s.le
    let g : Mor (B.high s.a).inB (B.grade s).inB := B.gradeπ s
    refine ⟨_, U.map g (U.pre (j s.a) hq), ?_⟩
    rw [Slab.diff, sub_le_iff_le_add']
    have eq : i ≫ₐ j s.a = j s.b := B.highMap_highι s.le
    unfold f
    rw [← eq, W.pre_seq]
    apply W.discrepancy_split
    · rw [← e.app_top (X := (B.high s.b).inB),
        ← e.app_bot (X := (B.grade s).inB),
        ← e.app_map, ← e.app_pre]
      refine congrArg _ ?_
      change ((B.high s.b).map _ (B.highMap s.le)).push ⊤ =
        ((B.high s.a).map _ (B.gradeπ s)).pull ⊥
      rw [Mor.push_top, Mor.pull_bot, B.range_map_highMap, B.ker_map_gradeπ]
    · rw [← e.app_top (X := (B.high s.b).inB), ← e.app_map]
      exact zero ..
  have le : Slab.whole.diff f ≤ 0 := by
    apply Slab.nonpos_of_narrow (μ := B.slope) (rk p) K
    · intro s
      obtain ⟨r, _, hr⟩ := aux s
      erw [← B.rank_grade', ← mass]
      exact hr.trans (W.discrepancy_le p r)
    · rintro ε hε s ⟨a, ha, hb⟩
      obtain ⟨r, mem, hr⟩ := aux s
      obtain ⟨y, hy⟩ := narrow _ _ _ (B.inRange_grade s ha hb)
      erw [← B.rank_grade', ← mass]
      exact hr.trans (small ε hε y a hy r mem)
  change f ⊥ - f ⊤ ≤ 0 at le
  refine le_trans (b := f ⊥) ?_ ((sub_nonpos.mp le).trans ?_)
  · have surj : W.map (j ⊥) ⊤ = ⊤ := by
      rw [← e.app_top (X := (B.high ⊥).inB), ← e.app_top (X := B.inB), ← e.app_map]
      refine congrArg _ ?_
      change ((B.high ⊥).map _ (B.highι ⊥)).push ⊤ = ⊤
      rw [Mor.push_top, B.range_map_highι, Score.geE_bot]
    simpa only [surj, inf_top_eq] using
      W.discrepancy_restrict p (j ⊥) q (by rw [surj, W.discrepancy_top])
  · refine (W.discrepancy_le p (W.pre (j ⊤) q)).trans ?_
    rw [mass, Bundle.inB, B.rank_high, Score.geE_top, rk_bot, mul_zero]

end ArithmeticIntersections.Elim
end OAI.NumberTheory.Langlands
