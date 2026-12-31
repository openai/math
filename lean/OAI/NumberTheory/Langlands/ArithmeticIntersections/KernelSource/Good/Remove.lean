module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Collect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Surface
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Masked tests, prior removal

Both bounds with arbitrary mask of asymptotically zero cost.
Approximate the translates of a second core target by such masks
and compare two instances using the same mask.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open FiniteTest Combinatorics.Langlands.AsymTest
open scoped Ac NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} {A : R.Bundle} {X : A.Cut} {w : ℝ}
    [CoreAPI] [GermExactAPI] [SuccessiveAPI] [UpperAPI]

namespace Good

open CategoryTheory.Langlands Combinatorics.Langlands

variable (hk : k.Good s m)
include hk

omit hk [CoreAPI] [GermExactAPI] [SuccessiveAPI] [UpperAPI] in
private lemma rk_inf_div {α : Type*} [Lattice α] [Ranked α]
    {x y : α} {b e : ℝ} (hb : 0 < b) (hg : gap x y ≤ b * e) (z : α) :
    rk (z ⊓ x) / b ≤ rk (z ⊓ y) / b + e := by
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀' hb]
  exact (sub_le_sub_left (rk_mono inf_le_right) _).trans
    ((gap_inf₂ z x z y).trans (by simpa))

/-- Lower mask bound. Any other condition passing for cost d
may be added. Approximate sections by witnesses. -/
lemma lower_mask (hw : 0 ≤ w) (hx : s.Core A X) (g : Profile G)
    {M : ℝ → A.Cut} (hm : A.IsMask M)
    {S : ℝ → (A.tensor (k.T w)).Cut} {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ Y : ℝ → A.Cut, (∀ n, Y n ≤ X) → k.Pass w 1 A Y S (fun _ => d))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A.degree.capacity (M n ⊓ X) (w-g.mass) - d ≤
      rk (S n ⊓ (tRight (k.T w).gen).sub (M n) ⊓
        k.prior s w A X (g.right (tauBack n))) / k.mult + ε := by
  rcases hw.eq_or_lt with rfl|hw'
  · refine .of_forall fun n => ?_
    rw [hx.neutral.capacity_nonpos_width _ (sub_nonpos.mpr g.mass_nonneg)]
    exact (sub_nonpos.mpr hd).trans
      (add_nonneg (div_nonneg (rk_nonneg _) hk.mult_pos.le) hε.le)
  choose Y hy hyr hyval using fun n => A.exists_capacity (M n ⊓ X) (w-g.mass)
  have hyx (n) : Y n ≤ X := (hy n).trans inf_le_right
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,had,haf⟩ := hk.near_sections hw hx (mul_pos hk.mult_pos he)
  have hp := ((hs Y hyx).inf (hk.pass_prior 1 Y hw hx.neutral g)).inf
    (hk.pass_meet hw hx a hyx)
  filter_upwards [hp.masked hk hw' hx.neutral hyr hm (fun n => (hy n).trans inf_le_left) he] with n h
  rw [scale_one,one_mul,one_mul,one_mul,inf_right_comm] at h
  have hd' := hk.sample.action.dist_act (hk.core_sections hw hx)
    (hk.core_meet hw hx a) (tauBack n)
  rw [hk.act_sections hw hx,dist_comm] at hd'
  have hg := (gap_le_rdist ..).trans (hd'.trans_le had.le)
  rw [prior, inf_comm (k.sections ..), ← inf_assoc, inf_right_comm (S n), hyval]
  have h' := h.trans (add_le_add (rk_inf_div hk.mult_pos hg _) le_rfl)
  linarith only [h', (div_le_iff₀' hk.mult_pos).mpr haf]

lemma gap_pass (hw : 0 ≤ w) (hx : s.Core A X)
    {Z : (A.tensor (k.T w)).Cut} (hz : s.Core (A.tensor (k.T w)) Z) {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ Y : ℝ → A.Cut, (∀ n, Y n ≤ X) → k.Pass w 1 A Y
      (fun n => s.act (A.tensor (k.T w)) (tauBack n) Z) (fun _ => d)) :
    gap (k.sections s w A X) Z ≤ k.mult * d := by
  have hl : A.degree.capacity X w - d ≤ rk (Z ⊓ k.sections s w A X) / k.mult := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n,h⟩ := (hk.lower_mask hw hx 0 hx.neutral.top_mask hd hs hε).exists
    have hc := hk.core_sections hw hx
    have ha := hk.sample.action
    rw [← ha.rk_act (ha.core_inf hz hc) (tauBack n), ha.act_inf hz hc, hk.act_sections hw hx]
    simpa [prior,hk.ker_zero hw] using h
  rw [le_div_iff₀' hk.mult_pos,mul_sub,← (hk.result hw hx).rank,inf_comm] at hl
  exact sub_le_comm.mp hl

lemma mask_error (hw : 0 ≤ w) (hx : s.Core A X) (g : Profile G)
    {M : ℝ → A.Cut} (hm : A.IsMask M) :
    Tendsto (fun n => rk ((tRight (k.T w).gen).sub (M n) ⊓
        k.prior s w A X (g.right (tauBack n))) / k.mult -
      A.degree.capacity (M n ⊓ X) (w-g.mass)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨B,hb,h⟩ := hk.repeated_mask hw hx g hm he
  obtain ⟨f,hp,hf,hfee⟩ := exists_thin
    (h.and (hk.small_sum_fee hx hb (mul_pos hk.mult_pos he)))
  filter_upwards [hf hp, hk.lower_mask hw hx g hm le_rfl
    (fun _ _ => Pass.top hk.toRankLaws) he] with n ⟨a,ha,hb,h⟩ hl
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · rw [top_inf_eq] at hl
    linarith only [hl,hε]
  · rw [prior,inf_comm (k.sections ..), ← inf_assoc]
    have hg := ((hk.result hw hx).gap_meet a).trans (hfee a ha hb)
    exact (sub_le_sub_right (rk_inf_div hk.mult_pos hg _) _).trans_lt (by linarith only [h,hε])

lemma tendsto_mask (hw : 0 ≤ w) (hx : s.Core A X) {Y : A.Cut} (hy : s.Core A Y) (g : Profile G)
    {M : ℝ → A.Cut} (hm : A.IsMask M)
    (hd : Tendsto (fun n => dist (s.act A (tauBack n) Y) (M n)) atTop (𝓝 0)) :
    Tendsto (fun n => A.degree.capacity (M n ⊓ X) (w-g.mass)) atTop
      (𝓝 (rk (k.prior s w A X g ⊓ (tRight _).sub Y) / k.mult)) := by
  have ha := hk.sample.action
  have hb := hk.source.neutral hw
  have he (z) : rk (k.prior s w A X g ⊓ (tRight _).sub Y) =
      rk ((tRight _).sub (s.act A z Y) ⊓ k.prior s w A X (g.right z)) := by
    have hc := hk.core_sections hw hx
    have hg := hk.ker_core hw g
    have h1 := ha.core_tLeft hg hx.neutral
    have h2 := ha.core_tRight hy hb
    have hp := ha.core_inf hc h1
    unfold prior
    rw [← ha.rk_act (ha.core_inf hp h2) z, ha.act_inf hp h2, ha.act_inf hc h1,
      hk.act_sections hw hx, ha.act_tLeft hg hx.neutral, ha.act_tRight hy hb, hk.act_kernel hw,
      inf_comm]
  have ht : Tendsto (fun n => rk ((tRight _).sub (M n) ⊓ k.prior s w A X (g.right (tauBack n))))
      atTop (𝓝 (rk (k.prior s w A X g ⊓ (tRight _).sub Y))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := hd.mul_const (k.T w).rank
    rw [zero_mul] at h
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    rw [dist_comm,Real.dist_eq,he (tauBack n)]
    refine (abs_rk_sub_le_rdist ..).trans ((le_add_of_nonneg_left (rdist_nonneg ..)).trans
      ((rdist_sup_add_rdist_inf ..).trans ?_))
    rw [rdist_self,add_zero,rdist_eq,dist_eq_rdist,rdist_eq,
      ← (tRight_exact _).sub_sup, ← (tRight_exact _).sub_inf,
      Sb.rk_tRight_sub,Sb.rk_tRight_sub,← sub_mul]
    exact le_rfl
  simpa using (ht.div_const k.mult).sub (hk.mask_error hw hx g hm)

lemma rank_prior (hw : 0 ≤ w) (hx : s.Core A X) (g : Profile G) :
    rk (k.prior s w A X g) = k.mult * A.degree.capacity X (w-g.mass) := by
  have ha := hk.sample.action
  have ht := hk.tendsto_mask hw hx (ha.core_top hx.neutral) g hx.neutral.top_mask
    (by simp [ha.act_top hx.neutral])
  simp only [top_inf_eq, AF.sub_top, inf_top_eq] at ht
  rw [mul_comm]
  exact (div_eq_iff hk.mult_pos.ne').mp (tendsto_nhds_unique ht tendsto_const_nhds)

lemma remove_prior {l : KernelSource R G} (hl : l.Good s m) {v : ℝ} (hv : 0 ≤ v)
    (hx : s.Core A X) {Y : A.Cut} (hy : s.Core A Y) {g : Profile G} (h : w-g.mass = v) :
    rk (k.prior s w A X g ⊓ (tRight _).sub Y) / k.mult =
      rk (l.sections s v A X ⊓ (tRight _).sub Y) / l.mult := by
  have hw : 0 ≤ w := by linarith only [hv,h,g.mass_nonneg]
  have hc : A.Cheap (fun n => s.act A (tauBack n) Y) := by
    simpa using hy.family.cheap 1
  obtain ⟨M,e,hd,he,hM⟩ := hc.exists_approx
  have hr (n) : A.Rational (M n) := by
    by_contra hn
    simpa [Arith.Bundle.d_eq_bot.mpr hn] using hM n
  have hm : A.IsMask M := by
    have ht := he.const_sub 0
    rw [sub_zero] at ht
    refine ⟨hr,tendsto_of_tendsto_of_tendsto_of_le_of_le
      ht tendsto_const_nhds ?_ ?_⟩
    · exact fun n => EReal.coe_le_coe_iff.mp ((hM n).trans_eq (hr n).valD_eq.symm)
    · exact fun n => EReal.coe_nonpos.mp ((hr n).valD_eq.trans_le (hx.neutral.nonpos _))
  refine tendsto_nhds_unique (hk.tendsto_mask hw hx hy g hm hd) ?_
  simpa [h,prior,hl.ker_zero hv] using hl.tendsto_mask hv hx hy 0 hm hd

end Good
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
