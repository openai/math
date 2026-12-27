module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hadamard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Complex Filter Topology Set
open BSDSpec.Taylor Page

variable (E : EC ℚ)

/-- Partial products. -/
def hBlock (s : Finset Half) (z : ℂ) : ℂ :=
  ∏ t ∈ s, (1 + z^2 / ((t:ℝ):ℂ)^2) ^ E.page.m t

theorem diff_hBlock (s : Finset Half) : Differentiable ℂ (E.hBlock s) := by
  unfold hBlock; fun_prop

variable [HalfPlane]

private abbrev Tickets := Σ t : Half, Fin (E.page.m t)

private theorem tickets_summable : Summable fun i : E.Tickets => 1/(i.1:ℝ)^2 := by
  refine (summable_sigma_of_nonneg (fun i => by positivity)).mpr
    ⟨fun t => (hasSum_fintype _).summable, E.page_summable.congr (fun t => ?_)⟩
  simp [tsum_fintype, div_eq_mul_inv]

private theorem product_convergence :
    ∃ p : ℂ → ℂ, TendstoLocallyUniformly E.hBlock p atTop := by
  classical
  let α (i : E.Tickets) (z : ℂ) := z^2 / ((i.1:ℝ):ℂ)^2
  let p (z : ℂ) := ∏' i, (1 + α i z)
  have hp : HasProdLocallyUniformlyOn (fun i z => 1 + α i z) p univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_id.pow 2)
    refine (E.tickets_summable.mul_left C).hasProdUniformlyOn_one_add hK
      (Eventually.of_forall fun i z hz => ?_) (fun i => by unfold α; fun_prop)
    unfold α
    rw [norm_div, norm_pow (n:=2) (a:=((i.1:ℝ):ℂ)), norm_real,
      Real.norm_of_nonneg (show 0 < (i.1:ℝ) from i.1.property).le, mul_one_div]
    exact div_le_div_of_nonneg_right (hC z hz) (sq_nonneg _)
  let g (s : Finset Half) : Finset E.Tickets := s.sigma fun _ => Finset.univ
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop (t.image Sigma.fst)] with s hs i hi
    exact Finset.mem_sigma.mpr ⟨hs (Finset.mem_image_of_mem _ hi), Finset.mem_univ _⟩
  refine ⟨p, fun u hu z => ?_⟩
  obtain ⟨t,ht,he⟩ := tendstoLocallyUniformlyOn_univ.mp hp u hu z
  exact ⟨t, ht, by simpa [g,Finset.prod_sigma,α,hBlock] using hg.eventually he⟩

theorem page_m_H (t : Half) :
    E.page.m t ≠ 0 ↔ E.page.H (I*(t:ℝ)) = 0 := by
  have ht : 0 < (t:ℝ) := t.property
  rw [page_m_ne, Page.G, mul_eq_zero]
  simp [ht.ne']

private theorem atom_ne {z : ℂ} (hz : E.page.H z ≠ 0) (t : Half) :
    (1 + z^2 / ((t:ℝ):ℂ)^2) ^ E.page.m t ≠ 0 := by
  by_cases hm : E.page.m t = 0
  · simp [hm]
  have ht : 0 < (t:ℝ) := t.property
  have hn : ((t:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  refine pow_ne_zero _ fun h => hz ?_
  field_simp at h
  have hs : z^2 = (I*(t:ℝ))^2 := by
    rw [mul_pow, I_sq]
    linear_combination h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl|rfl
  · exact (E.page_m_H t).mp hm
  · rw [page_even]; exact (E.page_m_H t).mp hm

theorem hBlock_ne (s : Finset Half) {z : ℂ} (hz : E.page.H z ≠ 0) :
    E.hBlock s z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ => E.atom_ne hz t

private theorem logDeriv_hBlock (s : Finset Half) {z : ℂ} (hz : E.page.H z ≠ 0) :
    logDeriv (E.hBlock s) z =
      ∑ t ∈ s, E.page.m t * (2*z) / (((t:ℝ):ℂ)^2+z^2) := by
  unfold hBlock
  rw [logDeriv_fun_prod (fun i _ => E.atom_ne hz i) (fun _ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : 0 < (t:ℝ) := t.property
  have hn : ((t:ℝ):ℂ)^2 ≠ 0 := by simp [ht.ne']
  have hd := ((hasDerivAt_pow 2 z).div_const (((t:ℝ):ℂ)^2)).const_add 1
  refine (logDeriv_comp (f:=fun w => w ^ E.page.m t)
    (by fun_prop) hd.differentiableAt).trans ?_
  rw [logDeriv_pow, hd.deriv, one_add_div hn, div_div_eq_mul_div]
  norm_num
  have : ((t:ℝ):ℂ) ≠ 0 := by simp [ht.ne']
  field_simp

omit [HalfPlane] in
private theorem hBlocks_entire : ∀ᶠ s in atTop, DifferentiableOn ℂ (E.hBlock s) univ :=
  Eventually.of_forall fun s => (E.diff_hBlock s).differentiableOn

private theorem hBlock_limit_aux :
    TendstoLocallyUniformlyOn E.hBlock (fun z => E.page.H z / E.leadingCoeff) atTop univ := by
  obtain ⟨p,h⟩ := E.product_convergence
  have hp := tendstoLocallyUniformlyOn_univ.mpr h
  have hd := differentiableOn_univ.mp (hp.differentiableOn E.hBlocks_entire isOpen_univ)
  let S := {z : ℂ | 2 < z.re}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_re
  have hconn := (convex_halfSpace_gt reCLM.isLinear 2).isPreconnected
  have hn z (hz : z ∈ S) : E.page.H z ≠ 0 := by
    have hv := E.page_G_right ((by norm_num : (0:ℝ)<2).trans hz)
    rw [Page.G] at hv
    exact right_ne_zero_of_mul hv
  have hw z (hz : z ∈ S) : deriv p z = logDeriv E.page.H z * p z := by
    have lim := (hp.deriv E.hBlocks_entire isOpen_univ).tendsto_at (mem_univ z)
    have lim' := (E.page_logDeriv_far z hz)
    change Tendsto _ atTop _ at lim'
    refine tendsto_nhds_unique lim
      ((lim'.mul (hp.tendsto_at (mem_univ z))).congr (fun s => ?_))
    rw [← logDeriv_hBlock _ s (hn z hz), logDeriv_apply,
      div_mul_cancel₀ _ (E.hBlock_ne s (hn z hz))]
    rfl
  have hw' z (hz : z ∈ S) :
      HasDerivAt (fun w => p w / E.page.H w) 0 z := by
    convert! (hd z).hasDerivAt.div (E.page_H_entire z).differentiableAt.hasDerivAt
      (hn z hz) using 1
    rw [hw z hz, logDeriv_apply]
    have := hn z hz
    field_simp
    ring
  let c := p 3 / E.page.H 3
  have h3 : (3:ℂ) ∈ S := by norm_num [S]
  have he : EqOn p (fun z => c * E.page.H z) univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => hd.analyticAt z)
      (fun z _ => analyticAt_const.fun_mul (E.page_H_entire z))
      isPreconnected_univ (mem_univ 3) ?_
    filter_upwards [hS.mem_nhds h3] with z hz
    exact (div_eq_iff (hn z hz)).mp (hS.is_const_of_deriv_eq_zero hconn
      (fun z hz => (hw' z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hw' z hz).deriv)
      hz h3)
  have h0 : p 0 = 1 := tendsto_nhds_unique (hp.tendsto_at (mem_univ 0))
    (by simp [hBlock])
  have hc := he (mem_univ 0)
  simp only [h0,page_H_zero] at hc
  suffices (fun z => E.page.H z / E.leadingCoeff) = p by rwa [this]
  funext z
  rw [he (mem_univ z), div_eq_iff E.leadingCoeff_ne]
  linear_combination E.page.H z * hc

open scoped ComplexOrder

omit [HalfPlane] in
theorem hBlock_one_le (s : Finset Half) (x : ℝ) : 1 ≤ E.hBlock s x := by
  apply Finset.one_le_prod₀
  intro t _
  apply one_le_pow₀
  rw [le_add_iff_nonneg_right]
  exact div_nonneg (by exact_mod_cast sq_nonneg x) (by exact_mod_cast sq_nonneg (t:ℝ))

theorem page_ratio_positive (x : ℝ) : 0 < E.page.H x / E.leadingCoeff :=
  zero_lt_one.trans_le (ge_of_tendsto (E.hBlock_limit_aux.tendsto_at (mem_univ _))
    (Eventually.of_forall fun s => E.hBlock_one_le s x))

open P6.Three89.Split in
theorem page_lead_positive : 0 < E.leadingCoeff := by
  have hp : 0 < E.page.H 1 := by
    rw [show E.page.H 1 = E.page.G 1 by simp [Page.G], page_G,
      G_eq E (by norm_num), factor, cpow_one,
      entireL_eq_L E (by norm_num)]
    simp only [AV.L, add_sub_cancel_left]
    refine mul_pos (mul_pos (zero_lt_real.mpr (Apos E)) ?_) ?_
    · norm_num [Gamma_add_one]
    simpa using E.eulerCompatible.good.L_pos E.eulerCompatible.isReal
      (x:=1) (by norm_num)
  have h : 0 < E.page.H 1 / E.leadingCoeff := by simpa using E.page_ratio_positive 1
  simpa [hp.ne'] using div_pos hp h

theorem page_B_pos : 0 < E.page.B := by
  rw [page_B]; exact (pos_iff.mp E.page_lead_positive).1

theorem page_B_lead : E.leadingCoeff = (E.page.B : ℂ) := by
  rw [page_B]; exact Complex.ext rfl (pos_iff.mp E.page_lead_positive).2.symm

theorem page_G_pos {x : ℝ} (hx : 0 < x) : 0 < E.page.G x := by
  refine mul_pos (pow_pos (zero_lt_real.mpr hx) _) ?_
  simpa [E.leadingCoeff_ne] using mul_pos (E.page_ratio_positive x) E.page_lead_positive

theorem hBlock_limit :
    TendstoLocallyUniformlyOn E.hBlock (fun z => E.page.H z / E.page.B) atTop univ := by
  rw [← page_B_lead]; exact E.hBlock_limit_aux

theorem page_product (z : ℂ) :
    HasProd (fun t : Half => (1 + z^2 / ((t : ℝ) : ℂ)^2) ^ E.page.m t)
      (E.page.H z / E.page.B) :=
  E.hBlock_limit.tendsto_at (mem_univ z)

theorem page_logDeriv {z : ℂ} (hz : E.page.H z ≠ 0) :
    HasSum (fun t : Half =>
      E.page.m t * (2*z) / (((t : ℝ) : ℂ)^2 + z^2)) (logDeriv E.page.H z) := by
  have hb : (E.page.B : ℂ) ≠ 0 := ofReal_ne_zero.mpr E.page_B_pos.ne'
  have hd := E.hBlock_limit.deriv E.hBlocks_entire isOpen_univ
  have h := (hd.tendsto_at (mem_univ z)).div (E.hBlock_limit.tendsto_at (mem_univ z))
    (div_ne_zero hz hb)
  rw [deriv_div_const, div_div_div_cancel_right₀ hb] at h
  exact h.congr (fun s => E.logDeriv_hBlock s hz)

theorem page_logDeriv_finish {z : ℂ} (hz : z ≠ 0) (hne : E.page.G z ≠ 0) :
    HasSum (fun t : Half =>
      E.page.m t * (2*z) / (((t : ℝ) : ℂ)^2 + z^2))
      (logDeriv E.page.G z - (E.page.r : ℂ)/z) := by
  rw [Page.G] at hne
  have hv := right_ne_zero_of_mul hne
  unfold Page.G
  rw [logDeriv_fun_mul (f:=fun z => z ^ E.page.r) z (pow_ne_zero _ hz) hv (by fun_prop)
    (E.page_H_entire _).differentiableAt, logDeriv_pow, add_sub_cancel_left]
  exact E.page_logDeriv hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
