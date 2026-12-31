module

public import OAI.NumberTheory.Langlands.Profile.Mass

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.Profile.LowerTransport

/-!
# Regularity from transpose: surface recovery

Slice at fixed source width. Capacity slope bounds,
monotonicity, convexity, recovery.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} [Coherent R] (A : R.Bundle)

lemma Neutral.capacity_nonpos_width {A : R.Bundle} (h : A.Neutral)
    (X : A.Cut) {v : ℝ} (hv : v ≤ 0) :
    A.degree.capacity X v = 0 :=
  le_antisymm (A.degree.capacity_le_of_forall fun Y _ _ hd =>
    add_nonpos (EReal.coe_nonpos.mp (hd.trans (h.nonpos _)))
      (mul_nonpos_of_nonpos_of_nonneg hv (rk_nonneg Y)))
    (Degree.capacity_nonneg ..)

lemma recover_height (X : A.Cut) :
    Tendsto (fun v => ENNReal.ofReal (v * rk X - A.degree.capacity X v))
      atTop (𝓝 (A.height X)) := by
  simpa only [Function.comp_def, ← EReal.coe_neg, neg_sub, EReal.real_coe_toENNReal, height] using!
    (EReal.continuous_toENNReal.tendsto _).comp (A.degree.tendsto_capacity_sub X).neg

end Arith.Bundle

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
lemma dual_lsc {f : Profile G} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous f.dual := by
  simpa [Profile.lower_eq hf] using f.dual.lowerSemicontinuous_lower

variable {R : Arith} [Arith.Coherent R] {w v : ℝ}

/-- Cost deficit. -/
def deficit (k : KernelSource R G) (f : Profile G) (w v : ℝ) : ℝ :=
  v * max (w-f.mass) 0 - k.surface f w v

section
omit [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]

lemma surface_rw (k : KernelSource R G) (hw : 0 ≤ w) (f : Profile G) (v : ℝ) :
    k.surface f w v = (k.T w).degree.capacity (k.ker w f) v / k.mult :=
  ite_eq_left hw

lemma continuous_surface (k : KernelSource R G) (f : Profile G) (w : ℝ) :
    Continuous (k.surface f w) := by
  unfold surface
  split_ifs
  · exact (Degree.continuous_capacity ..).div_const _
  · exact continuous_const

end

namespace RankLaws

variable {k : KernelSource R G} (hk : k.RankLaws)
include hk

lemma surface_zero_left (f : Profile G) (hw : w ≤ f.mass) (v : ℝ) :
    k.surface f w v = 0 := by
  by_cases h : 0 ≤ w
  · rw [k.surface_rw h, hk.ker_bot h hw, Degree.capacity_bot, zero_div]
  · exact ite_eq_right h

lemma surface_zero_right (f : Profile G) (w : ℝ) (hv : v ≤ 0) :
    k.surface f w v = 0 := by
  by_cases h : 0 ≤ w
  · rw [k.surface_rw h, (hk.source.neutral h).capacity_nonpos_width _ hv,zero_div]
  · exact ite_eq_right h

lemma surface_nonneg (f : Profile G) (w v : ℝ) : 0 ≤ k.surface f w v := by
  unfold surface
  split
  · exact div_nonneg (Degree.capacity_nonneg ..) hk.mult_pos.le
  · exact le_rfl

lemma surface_monotone (f : Profile G) (w : ℝ) : Monotone (k.surface f w) := by
  intro v t h
  unfold surface
  split
  · exact div_le_div_of_nonneg_right (Degree.capacity_monotone _ _ h) hk.mult_pos.le
  · exact le_rfl

lemma surface_sub_le (f : Profile G) (w : ℝ) {v t : ℝ} (h : v ≤ t) :
    k.surface f w t - k.surface f w v ≤ (t-v) * max (w-f.mass) 0 := by
  by_cases hw : 0 ≤ w
  · rw [k.surface_rw hw, k.surface_rw hw,← sub_div,div_le_iff₀' hk.mult_pos,
      mul_left_comm,← hk.rk_ker hw]
    exact Degree.capacity_sub_le _ _ h
  · simpa [surface,hw] using mul_nonneg (sub_nonneg.mpr h) (le_max_right (w-f.mass) 0)

lemma surface_convex (f : Profile G) (w v t : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    k.surface f w (a*v+b*t) ≤ a*k.surface f w v + b*k.surface f w t := by
  unfold surface
  split
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (Degree.capacity_convex _ _ _ _ ha hb hab) hk.mult_pos.le
  · simp

lemma deficit_monotone (f : Profile G) (w : ℝ) : Monotone (k.deficit f w) := by
  intro v t h
  unfold deficit
  linarith only [hk.surface_sub_le f w h]

lemma deficit_nonneg (f : Profile G) (w : ℝ) (hv : 0 ≤ v) : 0 ≤ k.deficit f w v :=
  calc
    _ = k.deficit f w 0 := by rw [deficit,hk.surface_zero_right _ _ le_rfl]; simp
    _ ≤ _ := hk.deficit_monotone f w hv

lemma deficit_zero (f : Profile G) (hw : w ≤ f.mass) (v : ℝ) : k.deficit f w v = 0 := by
  rw [deficit,hk.surface_zero_left f hw,max_eq_right (sub_nonpos.mpr hw)]
  ring

lemma recover_deficit (f : Profile G) (w : ℝ) :
    Tendsto (fun v => ENNReal.ofReal (k.deficit f w v)) atTop (𝓝 (k.height w f)) := by
  rcases lt_or_ge w 0 with hw|hw
  · simp [k.height_of_neg hw,hk.deficit_zero f (hw.le.trans f.mass_nonneg)]
  rw [k.height_of_nonneg hw]
  refine (ENNReal.Tendsto.div ((k.T w).recover_height (k.ker w f))
    (Or.inr (ENNReal.ofReal_pos.mpr hk.mult_pos).ne')
    tendsto_const_nhds (Or.inl ENNReal.ofReal_ne_top)).congr (fun v => ?_)
  rw [← ENNReal.ofReal_div_of_pos hk.mult_pos,hk.rk_ker hw,sub_div,mul_left_comm v,
    mul_div_cancel_left₀ _ hk.mult_pos.ne',deficit,k.surface_rw hw]

lemma deficit_le (f : Profile G) (w v : ℝ) :
    ENNReal.ofReal (k.deficit f w v) ≤ k.height w f :=
  ge_of_tendsto (hk.recover_deficit f w) ((eventually_ge_atTop v).mono fun _ h =>
    ENNReal.ofReal_le_ofReal (hk.deficit_monotone f w h))

lemma height_eq_of_surface {l : KernelSource R G} (hl : l.RankLaws)
    {f : Profile G} (w : ℝ) (h : ∀ v, k.surface f w v = l.surface f w v) :
    k.height w f = l.height w f := by
  refine tendsto_nhds_unique (hk.recover_deficit f w) ((hl.recover_deficit f w).congr ?_)
  intro v
  rw [deficit, deficit, h]

/-- General scaling trick for height. -/
lemma height_of_surface_scaled {f g : Profile G} {u w r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hz : r * max (w-g.mass) 0 = s * max (u-f.mass) 0)
    (h : ∀ v, k.surface g w (r*v) = s * k.surface f u v) :
    k.height w g = ENNReal.ofReal s * k.height u f := by
  refine tendsto_nhds_unique
    ((hk.recover_deficit g w).comp (tendsto_id.const_mul_atTop hr))
    ((ENNReal.Tendsto.const_mul (hk.recover_deficit f u)
      (Or.inr ENNReal.ofReal_ne_top)).congr ?_)
  intro v
  simp only [Function.comp_apply,id_eq, deficit,h,
    ← ENNReal.ofReal_mul hs.le]
  congr 1
  rw [mul_sub,mul_left_comm s v,← hz]
  ring

end RankLaws
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
