module

public import OAI.NumberTheory.Langlands.Digit.ShellProof.ShellLaws
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Squared displacement via Fubini; completeness; shell API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


set_option autoImplicit false

open Set Filter MeasureTheory Real
open scoped Topology

namespace ShellProof

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {a b h k : ℝ} {U V : Shell p M}

local notation "fb" => fiber p M
local notation "sh" => shellOn p M a b
local notation "μ" => volume.restrict (Ioc a b)

variable [FiberFacts p M] [Sampling]

attribute [local instance] laws

local notation "ν" => volume.restrict (Ioi (0:ℝ))

def kg (U V : Shell p M) (t u : ℝ) : ℝ :=
  exp u * (fb).gap ((fb).delta (t * exp (-u)) (U u)) (V u)

lemma kg_meas (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    AEStronglyMeasurable (Function.uncurry (kg U V)) ((ν).prod μ) := by
  have c : Continuous (fun x : ℝ × ℝ => x.1 * exp (-x.2)) :=
    continuous_fst.mul (continuous_exp.comp continuous_snd.neg)
  refine AEStronglyMeasurable.mul (continuous_exp.comp continuous_snd).aestronglyMeasurable
    (((fb).continuous_gap.comp_aestronglyMeasurable
      (((fb).continuous_delta.comp_aestronglyMeasurable
        (c.aestronglyMeasurable.prodMk (meas hU).comp_snd)).prodMk
        (meas hV).comp_snd)).congr ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioc)] with x hx
  rw [(fb).see_val (hU.isLat hx), (fb).see_val (hV.isLat hx),
    (fb).see_val ((fb).valid_delta _ (hU.isLat hx))]

lemma kg_int (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    Integrable (Function.uncurry (kg U V)) ((ν).prod μ) := by
  refine (integrable_prod_iff (kg_meas hU hV)).mpr
    ⟨Eventually.of_forall (fun _ => ig (valid_delta _ hU) hV),
      Integrable.congr ((sh).integrableOn_gap_delta hU hV 0)
        (Eventually.of_forall fun t => ?_)⟩
  dsimp only
  rw [gap_eq]
  apply integral_congr_ae
  filter_upwards [nonneg (valid_delta t hU) hV] with u h
  exact (Real.norm_of_nonneg h).symm

omit [FiberFacts p M] [Sampling] in
lemma kg_area (u : ℝ) :
    (exp u)^2 * (fb).dSq (U u) (V u) =
      2 * ∫ t, kg U V t u + kg V U t u ∂ν := by
  let f (s : ℝ) := (fb).gap ((fb).delta s (U u)) (V u) + (fb).gap ((fb).delta s (V u)) (U u)
  simp only [kg, ← mul_add]
  change (exp u)^2 * (2 * ∫ t, f t ∂ν) = 2 * ∫ t, exp u * f (t * exp (-u)) ∂ν
  rw [integral_const_mul, integral_comp_mul_right_Ioi f 0 (exp_pos _),
    zero_mul, smul_eq_mul, exp_neg, inv_inv]
  ring

lemma integrable_dSq (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    Integrable (fun u => (exp u)^2 * (fb).dSq (U u) (V u)) μ := by
  simp_rw [kg_area]
  exact (((kg_int hU hV).add (kg_int hV hU)).integral_prod_right).const_mul 2

lemma dSq (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    (sh).dSq U V = ∫ u, (exp u)^2 * (fb).dSq (U u) (V u) ∂μ := by
  have hi : Integrable (Function.uncurry (fun t u => kg U V t u + kg V U t u)) ((ν).prod μ) :=
    (kg_int hU hV).add (kg_int hV hU)
  simp_rw [kg_area]
  rw [Geometry.dSq, integral_const_mul, ← integral_integral_swap hi]
  refine congrArg (2 * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  exact (integral_add (ig (valid_delta t hU) hV) (ig (valid_delta t hV) hU)).symm

/-! ## Completeness -/

lemma summable_ae (X : ℕ → Shell p M) (hv : ∀ n, IsShellOn (X n) a b)
    (hs : Summable (fun n => (sh).rank (X n) (X (n+1)))) :
    ∀ᵐ u ∂μ, Summable (fun n => (fb).rank (X n u) (X (n+1) u)) := by
  let f n u := exp u * (fb).rank (X n u) (X (n+1) u)
  let g n u := ENNReal.ofReal (f n u)
  have hf (n) : Integrable (f n) μ := ir (hv n) (hv (n+1))
  have hg (n) : AEMeasurable (g n) μ :=
    (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hn (n) (u) (hu : u ∈ Ioc a b) : 0 ≤ f n u :=
    mul_nonneg (exp_pos u).le ((fb).rank_nonneg ((hv n).isLat hu) ((hv (n+1)).isLat hu))
  have he (n) : (∫⁻ u, g n u ∂μ) = ENNReal.ofReal ((sh).rank (X n) (X (n+1))) := by
    rw [rank (hv n) (hv (n+1))]
    exact (ofReal_integral_eq_lintegral_ofReal (hf n)
      ((ae_restrict_mem measurableSet_Ioc).mono (hn n))).symm
  have hae : ∀ᵐ u ∂μ, (∑' n, g n u) < ⊤ := by
    apply ae_lt_top' (AEMeasurable.tsum hg)
    rw [lintegral_tsum hg]
    simp_rw [he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with u h hu
  exact (summable_mul_left_iff (exp_ne_zero u)).mp
    ((ENNReal.summable_toReal h.ne).congr (fun n => ENNReal.toReal_ofReal (hn n u hu)))

omit [Sampling] in
lemma fiberLimit (X : ℕ → Raw p M) (hb : ∀ n, Between h k (X n)) (hk : h ≤ k) :
    ∃ Y, Between h k Y ∧ (Summable (fun n => (fb).rank (X n) (X (n+1))) →
      Tendsto (fun n => (fb).rank (X n) Y) atTop (𝓝 0)) := by
  by_cases hs : Summable (fun n => (fb).rank (X n) (X (n+1)))
  swap
  · exact ⟨_, hb 0, fun h => (hs h).elim⟩
  let x n : (fb).Spot := ⟨_,(hb n).isLat⟩
  have hc : CauchySeq x := cauchySeq_of_summable_dist hs
  obtain ⟨Y,hY,t⟩ := FiberFacts.complete hk X (fun n => (hb n).window) (fun ε he =>
    let ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε he
    ⟨N, fun _ hm _ hn => (hN _ hm _ hn).le⟩)
  refine ⟨_, ⟨(fb).le_clip hk Y, (fb).clip_le ..⟩, fun _ => ?_⟩
  refine t.congr (fun n => ?_)
  let y : (fb).Spot := ⟨_,hY.valid⟩
  let z : (fb).Spot := ⟨_,(fb).valid_clip h k hY.valid⟩
  have hz : dist z y = 0 := hY.rank_clip
  change dist (x n) y = dist (x n) z
  linarith only [dist_triangle (x n) y z, dist_triangle (x n) z y, dist_comm y z, hz]

lemma fastLimit (X : ℕ → Shell p M) (hv : ∀ n, IsShellOn (X n) a b)
    (hb : ∀ n, BetweenOn h k (X n) a b) (hk : h ≤ k)
    (hs : Summable (fun n => (sh).rank (X n) (X (n+1)))) :
    ∃ Y, (sh).Window h k Y ∧ Tendsto (fun n => (sh).rank (X n) Y) atTop (𝓝 0) := by
  choose! Y hbY t using fun u (hu : u ∈ Ioc a b) =>
    fiberLimit _ (fun n => hb n hu) (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
  have hb' : BetweenOn h k Y a b := fun _ => hbY _
  have hae : ∀ᵐ u ∂μ, Tendsto (fun n => (fb).rank (X n u) (Y u)) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, summable_ae X hv hs] using t
  have hy := of_ae_limit X hb' hv hae
  exact ⟨_, window hy hb', tendsto_rank hy hv hb hae⟩

lemma complete : (sh).Complete := by
  intro h k hk X hw hc
  let x n : (sh).Spot := ⟨_,(hw n).valid⟩
  have hx : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε he =>
    let ⟨N,hN⟩ := hc _ (half_pos he)
    ⟨N, fun _ hm _ hn => (hN _ hm _ hn).trans_lt (half_lt_self he)⟩
  obtain ⟨f,hf,hs⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq x hx
  let z n : (sh).Spot := ⟨_,(sh).valid_clip h k (hw (f n)).valid⟩
  have hs' : Summable (fun n => dist (z n) (z (n+1))) := by
    refine Summable.of_nonneg_of_le (fun n => dist_nonneg) (fun n => ?_) hs
    rw [dist_comm]
    exact (sh).rank_clip_le (hw _).valid (hw _).valid h k
  obtain ⟨Y, hwY, t⟩ := fastLimit _ (fun n => (z n).ok)
    (fun _ => clip_betweenOn hk) hk hs'
  refine ⟨_,hwY,?_⟩
  let y : (sh).Spot := ⟨_,hwY.valid⟩
  change Tendsto (fun n => dist (x n) y) _ _
  rw [← tendsto_iff_dist_tendsto_zero]
  apply tendsto_nhds_of_cauchySeq_of_subseq hx hf.tendsto_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t
  have e : dist (z n) (x (f n)) = 0 := (hw _).rank_clip
  refine (dist_triangle _ (z n) _).trans_eq ?_
  rw [Function.comp_apply, dist_comm _ (z n), e, zero_add]
  rfl

lemma facts [Module.Finite (AinfC p) M] : ShellFacts p M a b where
  laws := laws
  complete := complete
  step := step
  concat := concat
  of_ae_limit V := of_ae_limit V
  shift_var := shift_var
  tendsto_rank := tendsto_rank
  approx_fg hU _ := approx_fg hU
  integrable_gap := ig
  gap_zero := gap_zero
  integrable_dSq := integrable_dSq
  dSq := dSq

lemma shellAPI [FiberAPI] : ShellAPI where
  shellFacts _ _ _ _ _ _ _ _ _ := facts

end ShellProof

end OAI.NumberTheory.Langlands.Digit

