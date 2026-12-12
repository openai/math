module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivative
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Calculus in charts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : X → E}

section
variable [DecidableEq I]

lemma chart_sum (z : X → I → ℂ) (f : X → E) (x v) :
    chartDeriv z f x v = ∑ i, v i • ax z i f x := by
  simp only [← chartDeriv_single,← map_sum,Finset.univ_sum_single]

lemma chart_wheel (b) (h : ∀ i, spoke b i (z x) ≠ 0) (f : X → E) (v) :
    chartDeriv z f x v = ∑ i, (v i / spoke b i (z x)) • wheel z b i f x := by
  simp only [wheel, ← mul_smul, div_mul_cancel₀ _ (h _)]
  exact chart_sum ..

omit [DecidableEq I] in
lemma chart_const (z : X → I → ℂ) (c : E) (x) (v) :
    chartDeriv z (fun _ => c) x v = 0 := by simp [chartDeriv,Function.comp_def]

variable [Plots X]

lemma ax_congr (hz : HolIsoAt z x) (h : f =ᶠ[𝓝 x] g) (i) :
    ax z i f x = ax z i g x := by simp only [ax, chartDeriv_congr hz h]

lemma wheel_congr (hz : HolIsoAt z x) (h : f =ᶠ[𝓝 x] g) (b i) :
    wheel z b i f x = wheel z b i g x := by simp only [wheel, ax_congr hz h]

variable {Y : Type} [TopologicalSpace Y] [Plots Y] {y : Y} {p : Y → X}

-- As chartDeriv_comp
omit [DecidableEq I] in
lemma chart_pull (hp : HolIsoAt p y) (hz : HolIsoAt z (p y)) (f : X → E) :
    chartDeriv (z ∘ p) (f ∘ p) y = chartDeriv z f (p y) :=
  chartDeriv_eq (hz.comp hp) _ (g := f ∘ localInv z (p y))
    (((localInv_left hz).symm.fun_comp f).comp_tendsto hp.holAt.continuousAt)

lemma wheel_pull (hp : HolIsoAt p y) (hz : HolIsoAt z (p y)) (f : X → E) (b i) :
    wheel (z ∘ p) b i (f ∘ p) y = wheel z b i f (p y) := by
  rw [wheel_eq,chart_pull hp hz,wheel_eq,Function.comp_apply]

end

variable [Plots X] [NormedSpace ℝ E] [Plots E] [IsHolModel E] [CompleteSpace E]

lemma along' {c : ℂ → X} {t} (hz : HolIsoAt z (c t)) (hc : HolAt c t) {v}
    (hv : HasDerivAt (fun s => z (c s)) v t) (hf : HolAt f (c t)) :
    HasDerivAt (fun s => f (c s)) (chartDeriv z f (c t) v) t :=
  ((hasFDerivAt_chartDeriv hz hf).comp_hasDerivAt (l := f ∘ localInv z (c t)) _ hv).congr_of_eventuallyEq
    (((localInv_left hz).symm.fun_comp f).comp_tendsto hc.continuousAt)

lemma chart_rep (hz : HolIsoAt z x) (hf : HolAt f x) :
    ∃ g, AnalyticAt ℂ g (z x) ∧ f =ᶠ[𝓝 x] g ∘ z :=
  ⟨f ∘ localInv z x, holAt_iff.mp ((show HolAt f (localInv z x (z x)) from
    (localInv_apply hz).symm ▸ hf).comp (holIsoAt_localInv hz).holAt),
    (localInv_left hz).symm.fun_comp f⟩

lemma chart_hol (hz : HolIsoAt z x) (hf : HolAt f x) (v : I → ℂ) :
    HolAt (fun y => chartDeriv z f y v) x := by
  obtain ⟨g,hg,eq⟩ := chart_rep hz hf
  have h : AnalyticAt ℂ (fun y => fderiv ℂ g y v) (z x) :=
    ((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp hg.fderiv
  exact ((holAt_iff.mpr h).comp hz.holAt).congr
    ((eventually_chartDeriv_eq hz f eq).symm.fun_comp (· v))

lemma chart_change {J : Type} [Fintype J] {w : X → J → ℂ}
    (hz : HolIsoAt z x) (hw : HolIsoAt w x) (hf : HolAt f x) (v) :
    chartDeriv z f x v = chartDeriv w f x (chartDeriv z w x v) := by
  obtain ⟨c,rfl,hc,h⟩ := curve hz v
  exact (along hz hc h hf).unique (along hw hc (along hz hc h hw.holAt) hf)

lemma chart_smul {a : X → ℂ} (hz : HolIsoAt z x)
    (ha : HolAt a x) (hf : HolAt f x) (v) :
    chartDeriv z (fun y => a y • f y) x v =
      a x • chartDeriv z f x v + chartDeriv z a x v • f x := by
  obtain ⟨c,rfl,hc,h⟩ := curve hz v
  exact (along hz hc h (ha.smul hf)).unique ((along hz hc h ha).smul (along hz hc h hf))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma chart_clm (hz : HolIsoAt z x) (hf : HolAt f x) (L : E →L[ℂ] F) (v) :
    chartDeriv z (fun y => L (f y)) x v = L (chartDeriv z f x v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp _ (hasFDerivAt_chartDeriv hz hf)).fderiv v

lemma chart_apply {J : Type} [Fintype J] {u : X → J → E}
    (hz : HolIsoAt z x) (hu : HolAt u x) (v) (j) :
    chartDeriv z (fun y => u y j) x v = chartDeriv z u x v j :=
  chart_clm hz hu (ContinuousLinearMap.proj j) v

variable [DecidableEq I]

lemma ax_hol (hz : HolIsoAt z x) (hf : HolAt f x) (i) : HolAt (ax z i f) x :=
  chart_hol hz hf _

omit [Fintype I] in
lemma spoke_hol (hz : HolIsoAt z x) (b i) : HolAt (fun y => spoke b i (z y)) x := by
  unfold spoke
  split_ifs
  · exact hz.holAt.apply i
  · exact regAt_const

lemma wheel_hol (hz : HolIsoAt z x) (hf : HolAt f x) (b i) : HolAt (wheel z b i f) x :=
  (spoke_hol hz b i).smul (ax_hol hz hf i)

lemma wheel_clm (hz : HolIsoAt z x) (hf : HolAt f x) (L : E →L[ℂ] F) (b i) :
    wheel z b i (fun y => L (f y)) x = L (wheel z b i f x) := by
  rw [wheel_eq,wheel_eq,chart_clm hz hf]

lemma const_of_ax (hz : HolIsoAt z x) (hf : HolAt f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ i, ax z i f y = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨g,hg,eq⟩ := chart_rep hz hf
  have hh : ∀ᶠ t in 𝓝 (z x), fderiv ℂ g t = 0 := by
    rw [← hz.map_nhds_eq, eventually_map]
    filter_upwards [h,eventually_chartDeriv_eq hz f eq] with y hy e
    apply ContinuousLinearMap.ext
    intro v
    rw [Function.comp_apply] at e
    rw [← e,chart_sum]
    simp [hy]
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hh)
  filter_upwards [eq, hz.holAt.continuousAt.eventually (Metric.ball_mem_nhds _ hr)]
    with y ey hy
  rw [ey,eq.self_of_nhds]
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball ..).isPreconnected
    (fun _ ht => (k ht).1.differentiableAt.differentiableWithinAt)
    (fun _ ht => (k ht).2) hy (Metric.mem_ball_self hr)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
