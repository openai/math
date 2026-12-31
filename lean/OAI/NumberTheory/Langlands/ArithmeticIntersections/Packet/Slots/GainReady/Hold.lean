module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Enclose
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Height

/-!
# Finding a nonzero finite-height cut under a targeted slot
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [T2Space G] [SecondCountableTopology G]
  [Zoom] [ZoomGeometry] [A.DivisorAlgebra]

variable {f X Z : Profile G} {g : Chart G ι → Cut S → ℝ} {U : Cut S}
  [A.DivisorLaws] [A.SecantLaws] [Uncountable ι]

namespace GainReady

variable (h : A.GainReady)

include h

lemma seed_box [A.DetectionLaws] (i : ι) (l : LitBy f X Z) (hf : f.Jordan)
    (xp : 0 < X.mass) (hd : f.moment + X.mass < P.width)
    (sp : A.Sample f P U g)
    (near : U.gap (A.slot P (.single i X)) ≤ X.mass / 16) :
    ∃ t₀ : ℝ, ∀ Q : Chart G ι, t₀ < Q.width →
      A.seed g (3/4 * X.mass) Q (A.whole Q) ≤
        ((A.patchD i Z) + A.patchD i Z : A.Divisor) Q := by
  have xd := (le_add_of_nonneg_left f.moment_nonneg).trans_lt hd
  have cell : A.Sample f P (A.slot P (.single i X)) (A.tileGain f P.width i X) :=
    h.sample_trace (h.inv_cell ..) f rfl
  have bill {Q Y r} (hy : A.High g r Q Y) :
      (r - X.mass/16) * (A.obj Q).size Y ≤ A.tileGain f P.width i X Q Y := by
    rw [sub_mul, sub_le_iff_le_add]
    refine (((h.variation sp).viable _).high_lower hy).trans ?_
    rw [← sub_le_iff_le_add']
    exact (sp.compare cell h.mobile hy.has).trans
      (mul_le_mul_of_nonneg_right near hy.has.size_nonneg)
  -- Tail bounds this cell's row edge by X.mass * (f.mass+1).
  have lim := h.tail.limit hf (lt_sub_iff_add_lt.mpr hd) (sub_lt_self _ xp)
  let B := 16/7 * (f.mass+1)
  obtain ⟨t, ht⟩ := eventually_atTop.mp
    (((lim.eventually (gt_mem_nhds xp))).and
     (h.visible i hf l hd B (show 0 < X.mass/8 by positivity)))
  refine h.enclose sp.probe (show X.mass/2 < _ by linarith) (A.patchD i Z) t B ?_ ?_
  · intro Q tq
    let Y := A.seed g (X.mass/2) Q (A.whole Q)
    have hy : A.High g (X.mass/2) Q Y :=
      ((h.variation sp).viable _).high_seed _ (A.obj Q).has_hi
    have price := (bill hy).trans
      ((h.variation cell).mono hy.has (A.obj Q).has_hi hy.has.2)
    rw [h.gain_row f i xd] at price
    have row : excess A.number f P.width Q.width -
        excess A.number f (P.width-X.mass) Q.width < X.mass := (ht Q.width tq.le).1
    unfold excess at row
    change (A.obj Q).size Y ≤ 16/7 * (f.mass+1)
    apply le_of_mul_le_mul_left _ xp
    linarith only [row, price]
  · intro Q tq bq J jb high
    have price := bill high
    rw [← h.readCell_eq f i P.width X Q J, h.size_big _ (jb.trans bq.le)] at price
    have v := price.trans ((ht Q.width tq.le).2 J jb)
    apply le_of_mul_le_mul_left _ xp
    linarith only [v, mul_nonneg xp.le J.nonneg]

lemma finite_under [A.DetectionLaws] (i : ι)
    {p : Pack} (hp : p.width = 1)
    {s t : Strip G} (l : LitBy f s.profile Z) (hf : f.Jordan)
    (hd : f.moment + s.mass < 1) (test : Test f s t)
    {k : S.Gauge}
    (hu : (A.obj p.chart).Has U) (hs : Supports {p.wire} U)
    (finite : k.cut U ≠ ∞) (cover : A.atPack p (.single i s.profile) ≤ U)
    (near : U.rk ≤ 17/16 * s.mass) :
    ∃ t₀, ∀ q : Pack, t₀ < q.size → p.wire ≠ q.wire →
      k.Flat (A.tri p.chart q.chart f) →
      ∃ Y ≤ A.atPack q (.single i (Z+Z)), 0 < Y.rk ∧ k.cut Y ≠ ∞ := by
  obtain ⟨g, sp⟩ := h.sample f hu hs
  have pw : p.size = 1 := by simp [Pack.size, hp]
  have hd' : f.moment + s.profile.mass < (p.chart : Chart G ι).width := by simpa [pw]
  have xp : s.mass ≤ p.size := by linarith [f.moment_nonneg]
  obtain ⟨t₀, box⟩ := h.seed_box i l hf s.mass_pos hd' sp (by
    rw [A.slot_chart, Cut.gap_of_ge cover, h.mds.rk_atPack, MP.mass_single,
      min_eq_right (show s.profile.mass ≤ _ from xp)]
    change U.rk - s.mass ≤ s.mass / 16
    linarith only [near])
  refine ⟨max t₀ t.mass, fun q hq n flat => ?_⟩
  have tq := (max_lt_iff.mp hq).2
  let P : Chart G ι := p.chart
  let Q : Chart G ι := q.chart
  let Y := A.slot Q (.single i t.profile)
  have cell : A.Sample f P (A.slot P (.single i s.profile))
      (A.tileGain f P.width i s.profile) :=
    h.sample_trace (h.inv_cell ..) f rfl
  have hy : (A.obj Q).Has Y := h.mds.has_slot ..
  have val : A.tileGain f P.width i s.profile Q Y = s.mass * t.mass :=
    h.gain_test i (by simpa [P] using xp) test le_rfl (by simpa [Q] using tq.le)
  have gt : 3/4 * s.mass * Y.rk < g Q Y := by
    have ry : Y.rk = t.mass := by
      unfold Y Q
      rw [A.slot_chart, h.mds.rk_atPack, MP.mass_single]
      exact min_eq_right tq.le
    have cmp := cell.compare sp h.mobile hy
    rw [val, Cut.gap_eq_zero.mpr (by simpa [P, A.slot_chart] using cover)] at cmp
    rw [ry]
    linarith only [cmp, mul_pos s.mass_pos t.mass_pos]
  obtain ⟨W, ws, hw⟩ := sp.finite_seed h.toGenerated hp (Chart.apart_iff.mpr n)
    flat finite (mul_nonneg (by norm_num) s.mass_pos.le) hy gt
  have w := ws.trans (box Q (by simpa [Q] using (max_lt_iff.mp hq).1))
  unfold patchD Q at w
  rw [← h.mds.slotDivisor_add, ← Finsupp.single_add, A.slotDivisor_apply,
    A.slot_chart] at w
  exact ⟨W, w, hw⟩

end GainReady
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
