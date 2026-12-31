module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Remove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Stairs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LowTest
import OAI.NumberTheory.Langlands.Profile.LayerInduction
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Exact short tests of sections
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open FiniteTest Combinatorics.Langlands.AsymTest
open scoped RankMetric Ac NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} {A : R.Bundle} {X : A.Cut} {w : ℝ}
    [CoreAPI] [GermExactAPI] [SuccessiveAPI] [UpperAPI]

namespace Good
variable (hk : k.Good s m)
include hk

/-- Exact sharp test. Use single layers with a margin. With a high
target sitting inside X, the short-test defect is arbitrarily small
by continuity at 1. Thus the added fee vanishes. -/
theorem sharp_test (hw : 0 ≤ w) (hx : s.Core A X) {Y : A.Cut} (hy : s.Core A Y)
    {f : Profile G}
    (h : ∀ (γ : ReturnGerm P), γ.Selected s → ∀ (u : TimeGroup G),
      ∀ {b : ℝ}, 0 < b → b < scale (u * γ.theta s) * f u →
      γ.directed A (m * b) (fun _ => s.act A (u * γ.theta s) X)
        (fun n => s.act A (tauBack n) Y) = 0) :
    k.sections s w A X ≤ Y.boxPlus (k.ker w f) := by
  refine f.layer_induction (fun g => k.sections s w A X ≤ Y.boxPlus (k.ker w g))
    (by simp [hk.ker_zero hw]) ?_ ?_ ?closed
  · intro _ _ _ _ _ hu hv
    rw [hk.ker_sup hw,Sb.boxPlus_inf]
    exact le_inf hu hv
  case closed =>
    have hc : LipschitzWith ⟨A.rank,R.rank_nonneg _⟩ (fun Z : (k.T w).Cut => Y.boxPlus Z) :=
      .of_dist_le_mul (A.dist_boxPlus_r _ Y)
    exact isClosed_le continuous_const (hc.continuous.comp (hk.continuous_ker hw))
  intro U t a ht hta hua
  let g := U.layer t
  rw [show Y.boxPlus (k.ker w (U.layer t)) = k.test s w A Y g 1 by simp [test,hy.act_one,g]]
  apply gap_nonpos.mp
  rw [← mul_zero k.mult]
  apply hk.gap_pass hw hx (hk.core_test hw hy g 1) le_rfl
  intro Z hz ε hε
  let M := (a-t)/2
  have hM : 0 < M := half_pos (sub_pos.mpr hta)
  obtain ⟨η,hη,hη'⟩ := exists_between
    (show 1 < a/(M+t) from (lt_div_iff₀ (add_pos hM ht)).mpr (by unfold M; linarith))
  let c := U.size * (t+M)
  obtain ⟨d,hd,hcd⟩ : ∃ d : ℝ, 0 < d ∧ c*d < ε := by
    have hc : Tendsto (fun d => c*d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (a := 0)
        (tendsto_id.const_mul c))
    exact ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and
      (hc.eventually (gt_mem_nhds hε))).exists
  have hX : ∀ᶠ z in 𝓝 (1 : TimeGroup G), dist X (s.act A z X) < d := by
    have ht := tendsto_const_nhds.dist (a := X) (hx.family.continuous.tendsto 1)
    rw [hx.act_one,dist_self] at ht
    exact ht.eventually (gt_mem_nhds hd)
  have hr : Tendsto (fun F => k.mult*(F.moment/k.focal F)*c*d) (k.focusing w 1)
      (𝓝 (c*d)) := by
    simpa only [scale_one,one_mul,mul_div_cancel₀ _ hk.mult_pos.ne'] using
      ((((RankLaws.moment_focal k w 1).const_mul k.mult).mul_const c).mul_const d)
  let Y' := fun n => s.act A (tauBack n) Y
  have hy' : A.Cheap Y' := by simpa using hy.family.cheap 1
  have hf := k.aims_focusing w 1
  filter_upwards [hf.support hX, hf.le hM, hf.lsc, hk.focal_pos w 1,
    hr.eventually (ge_mem_nhds hcd)] with F hs hM' hf hp hr'
  have ha : Allows s m F U t A Z Y' (fun _ => d) := by
    refine ⟨fun _ => hd.le, ⟨d, fun _ => le_rfl⟩, η,hη,?_⟩
    intro γ hγ u hu α ha ha' b hlo hhi
    have hz' := scale_pos (u * γ.theta s)
    have hb := (mul_pos hz' (add_pos ha ht)).trans_le hlo
    have hmb := mul_pos hk.sample.pos hb
    have hu' := hs (show u*γ.theta s ∈ Function.support F from (ha.trans_le ha').ne')
    have hb' : b < scale (u*γ.theta s)*f u := by
      rw [mul_left_comm] at hhi
      exact hhi.trans_lt (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left
        (add_le_add (ha'.trans (hM' _)) le_rfl) (one_pos.trans hη).le).trans_lt
        (((lt_div_iff₀ (add_pos hM ht)).mp hη').trans_le (hua u hu))) hz')
    have hc := h γ hγ u hb hb'
    rw [γ.directed_eq,gap_eq_zero] at hc
    rw [γ.directed_eq,γ.lim_const]
    have hg := hγ.good hk.sample.places
    refine (gap_anti_right hc _).trans ((gap_mono_left (hg.bar_mono A _ hz) _).trans ?_)
    rw [hg.gap_bar _ hx.visible (hx.act_core _).visible,max_eq_left hmb.le]
    exact mul_le_mul_of_nonneg_left ((gap_le_rdist ..).trans hu'.le) hmb.le
  simp only [hk.act_test hw hy,one_mul]
  apply (hk.gain_layer hw hf hM' ht.le hx.neutral hy' ha).mono
  intro n
  rw [zero_add,← div_le_iff₀' hp,mul_div_right_comm,mul_div_right_comm _ _ (k.focal F),
    mul_div_assoc]
  exact hr'

omit [CoreAPI] [GermExactAPI] [SuccessiveAPI] [UpperAPI] [T2Space G]
    [SecondCountableTopology G] [Arith.Ambient R] in
private lemma trim_ker (hw : 0 ≤ w) (f : Profile G) {p : TimeGroup G → Prop}
    (h : ∀ᵐ x ∂(kappa G), p x) :
    ∃ g, k.ker w f = k.ker w g ∧ ∀ x, 0 < g x → g x = f x ∧ p x := by
  obtain ⟨U,hU,hu,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨f.restrict hu.compl,hk.ker_congr_ae hw ?_, ?_⟩
  · filter_upwards [show Uᶜ ∈ ae (kappa G) by simpa [mem_ae_iff] using hz] with x hx
    simp only [Profile.coe_restrict,Set.indicator_of_mem hx]
  · intro x
    rw [Profile.coe_restrict]
    by_cases hx : x ∈ Uᶜ
    · rw [Set.indicator_of_mem hx]
      exact fun _ => ⟨rfl,by_contra fun hn => hx (hU hn)⟩
    · simp [Set.indicator_of_notMem hx]

/-- Rectangle condition, even with null exceptions. -/
lemma diag_rect {l : KernelSource R G} (hl : l.Good s m)
    (hw : 0 ≤ w) {v : ℝ} (hv : 0 ≤ v) {f a b : Profile G}
    (h : ∀ᵐ y ∂(kappa G), ∀ᵐ x ∂(kappa G), 0 < a x → 0 < b y →
        a x + b y / scale (x*y⁻¹) ≤ f (x*y⁻¹)) :
    k.diagonal l s w v f ≤ (k.ker w a).boxPlus (l.ker v b) := by
  obtain ⟨g,he,hg⟩ := hl.trim_ker hv b h
  rw [he]
  apply hl.sharp_test hv (hk.ker_core hw f) (hk.ker_core hw a)
  intro γ hγ y c hc hcy
  let θ := γ.theta s
  let z := y*θ
  have hz := scale_pos z
  have hy := pos_of_mul_pos_right (hc.trans hcy) hz.le
  obtain ⟨hy',ha⟩ := hg y hy
  rw [hy'] at hy hcy
  obtain ⟨r,he,hr⟩ := hk.trim_ker hw a ha
  rw [he,hk.act_kernel hw,γ.directed_eq,gap_eq_zero]
  rw [show (fun n => s.act (k.T w) (tauBack n) (k.ker w r)) = k.low w θ (r.right θ) by
    funext n
    rw [hk.act_kernel hw,low,← Profile.right_mul,mul_inv_cancel_left]]
  apply hk.high_le_low hw hγ (mul_pos hk.sample.pos hc)
  intro t
  let x := t*θ⁻¹
  have et : x*y⁻¹ = t*z⁻¹ := by simp [z,x,mul_assoc]
  change 0 < r x → r x + _ ≤ f (t*z⁻¹)
  intro hp
  obtain ⟨hx',hx⟩ := hr x hp
  specialize hx (hp.trans_eq hx') hy
  rw [et,scale_mul,scale_inv,← div_eq_mul_inv, div_div_eq_mul_div] at hx
  rw [hx',mul_div_cancel_left₀ _ hk.sample.pos.ne']
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right
    (hcy.le.trans_eq (mul_comm _ _)) (scale_pos t).le)).trans hx

end Good
end KernelSource

lemma SharpAPI.of_tests [CoreAPI] [GermExactAPI] [SuccessiveAPI] [UpperAPI] : SharpAPI where
  sharp hk _ hw _ _ _ hx hy _ := hk.sharp_test hw hx hy
  leak_approx hk _ hw _ _ hx _ := hk.le_of_leak hw hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections
