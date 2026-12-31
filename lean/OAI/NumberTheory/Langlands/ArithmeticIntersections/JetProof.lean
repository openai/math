module

import OAI.NumberTheory.Langlands.Degree.HNMean

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Surface
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI

/-!
# Capacity and height of prior sections

Compute capacity by taking sections with a third factor.
After swapping, this is a diagonal section equality. Tensor
convolution, transpose back and monotone recovery.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open scoped Ac

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    [KernelAPI] {k l : KernelSource R G} (hk : k.Good s m) (hl : l.Good s m)
    {w v : ℝ} {A B : R.Bundle} {X : A.Cut}

namespace Good

open CategoryTheory.Langlands

include hk

omit hk [KernelAPI] [Arith.Ambient R] in
private lemma pull_right (a b : R.G) (X : Sb b) :
    (tBraid a b).hom.pull ((tRight a).sub X) = (tLeft a).sub X := by
  rw [← Sb.tensor_top, ← Sb.braid_push_tensor, (tBraid ..).hom_monic.pull_push, Sb.top_tensor]

lemma sec_right (hw : 0 ≤ w) (hx : s.Core A X) (hb : B.Neutral) :
    k.sections s w (A.tensor B) ((tRight B.gen).sub X) =
      (tSwapRight _ _ _).hom.pull ((tRight B.gen).sub (k.sections s w A X)) := by
  have hp : (A.tensor B).Integral (B.tensor A) (tBraid _ _).hom :=
    ⟨_,A.map_tBraid_hom B⟩
  have e : (tBraid _ _).hom.pull ((tLeft B.gen).sub X) = (tRight B.gen).sub X := by
    rw [← pull_right, ← Mor.seq_pull, tSymmetry,Mor.aid_pull]
  have h := hk.sample.action
  rw [← e,hk.sectionLaws.sections_pull hw (h.core_tLeft hx hb) (hx.neutral.tensor hb) hp,
    hk.sectionLaws.sections_tLeft hw hx hb,tSwapRight_hom,Mor.seq_pull,Mor.seq_pull,pull_right]

lemma prior_core (hv : 0 ≤ v) (hx : s.Core A X) (M : Profile G) :
    s.Core (A.tensor (k.T v)) (k.prior s v A X M) :=
  have h := hk.sample.action
  h.core_inf (h.core_clear (hx.neutral.tensor (hk.source.neutral hv))
    (hk.sectionLaws.clear_sections hv hx))
    (h.core_tLeft (hk.sectionLaws.core_ker hv _) hx.neutral)

lemma tensor_core (hw : 0 ≤ w) (hx : s.Core A X) (M : Profile G) :
    s.Core (A.tensor (k.T w)) (X.tensor (k.ker w M)) := by
  have h := hk.sample.action
  rw [Sb.tensor_eq_inf]
  exact h.core_inf (h.core_tRight hx (hk.source.neutral hw))
    (h.core_tLeft (hk.sectionLaws.core_ker hw _) hx.neutral)

include hl in
lemma sec_prior (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : s.Core A X) {M : Profile G}
    (hM : LowerSemicontinuous M) :
    l.sections s w (A.tensor (k.T v)) (k.prior s v A X M) =
      (tSwapRight _ _ _).hom.pull
        (k.sections s v (A.tensor (l.T w)) (X.tensor (l.ker w M.dual))) := by
  have ha := hx.neutral
  have h := hk.sample.action
  have hn := ha.tensor (hk.source.neutral hv)
  have hc := hk.sectionLaws.clear_sections hv hx
  have hK := hk.sectionLaws.core_ker hv M
  have hL := hl.sectionLaws.core_ker hw M.dual
  have hb := hl.source.neutral hw
  rw [prior,hl.sectionLaws.sections_inf hw (h.core_clear hn hc) (h.core_tLeft hK ha),
    hl.sectionLaws.sections_clear hw hn hc, hl.sectionLaws.sections_tLeft hw hK ha,
    Sb.tensor_eq_inf,hk.sectionLaws.sections_inf hv (h.core_tRight hx hb) (h.core_tLeft hL ha),
    hk.sec_right hv hx hb, hk.sectionLaws.sections_tLeft hv hL ha, Mor.pull_inf,
    ← Mor.seq_pull,tSwapRight_invol,Mor.aid_pull]
  congr 1
  rw [← Mor.seq_pull,tSwapRight_assoc,Mor.seq_pull]
  have ht := (hk.pair hl).diagonal_dual hv hw hM
  unfold diagonal at ht
  rw [ht,(tLeft_exact _).sub_pull]
  rfl

lemma prior_capacity [Arith.ChargeTensorAPI] (hx : s.Code A X) (hv : 0 ≤ v)
    {M : Profile G} (hM : LowerSemicontinuous M) (w : ℝ) :
    (A.tensor (k.T v)).degree.capacity (k.prior s v A X M) w =
      k.mult * ∫ t, k.surface M (v+t) w ∂hx.rational.subbundle.slope := by
  have hc := hk.prior_core hv hx.core M
  rcases lt_or_ge w 0 with hw|hw
  · simp [hc.neutral.capacity_nonpos_width _ hw.le,hk.surface_zero_right _ _ hw.le]
  have e : k.mult * (A.tensor (k.T v)).degree.capacity (k.prior s v A X M) w =
      k.mult * (A.tensor (k.T w)).degree.capacity (X.tensor (k.ker w M.dual)) v := by
    rw [← hk.sectionLaws.rk_sections hw hc,hk.sec_prior hk hv hw hx.core hM,
      ← hk.sectionLaws.rk_sections hv (hk.tensor_core hw hx.core _),IsoA.pull_eq_push]
    exact Length.sb_push_monic _ (IsoA.inv_monic _) _
  rw [mul_left_cancel₀ hk.mult_pos.ne' e,hx.rational.capacity_tensor,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => by
    dsimp only
    rw [(hk.pair hk).transpose hM,k.surface_rw hw,mul_div_cancel₀ _ hk.mult_pos.ne'])

lemma continuous_surface_left {M : Profile G} (hM : LowerSemicontinuous M) (w : ℝ) :
    Continuous (fun u => k.surface M u w) := by
  simp_rw [(hk.pair hk).transpose hM]
  exact k.continuous_surface M.dual w

lemma continuous_deficit_left {M : Profile G} (hM : LowerSemicontinuous M) (w : ℝ) :
    Continuous (fun u => k.deficit M u w) :=
  Continuous.sub (by fun_prop) (hk.continuous_surface_left hM w)

lemma prior_rank_slope (hx : s.Code A X) (hv : 0 ≤ v) (M : Profile G) :
    rk (k.prior s v A X M) =
      k.mult * ∫ t, max (v+t-M.mass) 0 ∂hx.rational.subbundle.slope := by
  rw [hk.sectionLaws.rk_prior hv hx.core, hx.rational.capacity_eq,Degree.capacity_top,
    Degree.profit_eq_callPayoff]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  change max (t - -(v-M.mass)) 0 = _
  dsimp
  congr 1
  ring

lemma prior_height [Arith.ChargeTensorAPI] (hx : s.Code A X) (hv : 0 ≤ v)
    {M : Profile G} (hM : LowerSemicontinuous M) :
    (A.tensor (k.T v)).height (k.prior s v A X M) =
      ENNReal.ofReal k.mult * ∫⁻ t, k.height (v+t) M ∂hx.rational.subbundle.slope := by
  let μ := hx.rational.subbundle.slope
  have hc : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ∫⁻ t, ENNReal.ofReal (k.deficit M (v+t) n) ∂μ)
      atTop (𝓝 (∫⁻ t, k.height (v+t) M ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => (ENNReal.continuous_ofReal.comp ((hk.continuous_deficit_left hM n).comp
        (continuous_const.add continuous_id))).aemeasurable
    · exact .of_forall fun t _ _ h => ENNReal.ofReal_le_ofReal
        (hk.deficit_monotone _ _ (Nat.cast_le.mpr h))
    · exact .of_forall fun t => (hk.recover_deficit M (v+t)).comp hc
  refine tendsto_nhds_unique (((A.tensor (k.T v)).recover_height
    (k.prior s v A X M)).comp hc)
    ((ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)).congr (fun n => ?_))
  have hi : Integrable (fun t => t) μ := Degree.hn_l1 _
  have hj : Integrable (fun t => (n : ℝ) * max (v+t-M.mass) 0) μ :=
    ((((integrable_const v).add hi).sub (integrable_const M.mass)).sup
      (integrable_const 0)).const_mul n
  have hs : Integrable (fun t => k.surface M (v+t) n) μ := by
    refine hj.mono' ((hk.continuous_surface_left hM n).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hk.surface_nonneg ..)]
    exact sub_nonneg.mp (hk.deficit_nonneg M (v+t) (Nat.cast_nonneg n))
  have hd : Integrable (fun t => k.deficit M (v+t) n) μ := hj.sub hs
  rw [← ofReal_integral_eq_lintegral_ofReal hd
    (.of_forall fun _ => hk.deficit_nonneg _ _ (Nat.cast_nonneg n)),
    ← ENNReal.ofReal_mul hk.mult_pos.le,Function.comp_apply,
    hk.prior_rank_slope hx hv,hk.prior_capacity hx hv hM]
  unfold deficit
  rw [integral_sub hj hs,integral_const_mul,mul_sub,mul_left_comm k.mult]

end Good
end KernelSource

theorem JetDegreeAPI.of_kernel [KernelAPI] [Arith.ChargeTensorAPI] : JetDegreeAPI where
  capacity_prior hk _ _ hx _ hv _ hM := hk.prior_capacity hx hv hM
  height_prior hk _ _ hx _ hv _ hM := hk.prior_height hx hv hM

end OAI.NumberTheory.Langlands.ArithmeticIntersections
