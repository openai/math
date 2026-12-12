module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.RegularSeries

/-!
# Uniform leading term on arcs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter _root_.Topology

variable {X : Type} [Var X] [QForm X]
variable {D : Type} [TopologicalSpace D] [Plots D]

open Function PowerSeries

omit [Plots D] in
lemma tip_le (d : D) : tip d ≤ 𝓝 (d,0) :=
  by rw [nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
omit [Plots D] in
lemma tip_ne (d : D) : ∀ᶠ z in tip d, z.2 ≠ 0 := tendsto_snd self_mem_nhdsWithin

namespace RegularSeries
variable {u : D → X} {f : D × ℂ → ℂ}

lemma zero_of_vertical (hf : RegularSeries u f)
    (h : ∀ d, taylorSeries 0 (curry f d) = 0)
    (d) : f =ᶠ[tip d] 0 := by
  have k := (hf.hol d).eventually
  rw [nhds_prod_eq] at k
  obtain ⟨s,hs,t,ht,k⟩ := mem_prod_iff.mp k
  obtain ⟨r,pos,hr⟩ := Metric.mem_nhds_iff.mp ht
  apply Eventually.filter_mono (tip_le d)
  rw [nhds_prod_eq]
  refine mem_prod_iff.mpr ⟨_,hs,_,Metric.ball_mem_nhds _ pos,?_⟩
  rintro ⟨y,z⟩ ⟨hy,hz⟩
  have a : AnalyticOnNhd ℂ (curry f y) (Metric.ball 0 r) := by
    intro q hq
    have : HolAt f (y,q) := k ⟨hy,hr hq⟩
    exact holAt_iff.mp (this.comp (regAt_const.prodMk regAt_id))
  exact a.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball ..).isPreconnected (Metric.mem_ball_self pos)
    ((taylorSeries_eq_zero_iff (hf.slice y)).mp (h y)) hz

lemma vertical_div (hf : RegularSeries u f) (d) (n : ℕ)
    (h : ∀ i < n, coeff i (taylorSeries 0 (curry f d)) = 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧
      (∀ᶠ q in 𝓝 0, f (d,q) = q^n * g q) ∧
      coeff n (taylorSeries 0 (curry f d)) = g 0 := by
  obtain ⟨g,hg,e⟩ := (natCast_le_analyticOrderAt (hf.slice d)).mp
    ((order_taylorSeries (hf.slice d)) ▸ nat_le_order _ _ h)
  simp only [sub_zero,smul_eq_mul] at e
  refine ⟨_,hg,e,?_⟩
  rw [taylorSeries_congr (show curry f d =ᶠ[_] fun q => q^n * g q from e),
    taylorSeries_fun_mul (show AnalyticAt ℂ (fun q : ℂ => q^n) 0 from analyticAt_id.pow _) hg,
    taylorSeries_fun_pow (show AnalyticAt ℂ (fun q : ℂ => q) 0 from analyticAt_id)]
  simp [coeff_X_pow_mul']

variable [CManifold D]

private lemma joint' (x) (hf : ∀ᶠ z in 𝓝[≠] 0, HolAt f (x,z))
    (hv : ∀ᶠ p in 𝓝 (x, (0:ℂ)), AnalyticAt ℂ (curry f p.1) p.2) :
    HolAt f (x,0) := by
  refine regAt_pi.mp (joint (f:=fun x q (_ : Unit) => f (x,q)) x
    (hf.mono fun _ h => regAt_pi.mpr fun _ => h)
    (hv.mono fun _ h => holAt_iff.mp (regAt_pi.mpr fun _ => holAt_iff.mpr h))) ()

lemma leading (hf : RegularSeries u f) (n : ℕ)
    (h : ∀ d i, i < n → coeff i (taylorSeries 0 (curry f d)) = 0)
    (d) :
    Tendsto (fun z => f z / z.2^n) (tip d)
      (𝓝 (coeff n (taylorSeries 0 (curry f d)))) := by
  classical
  let g (z : D × ℂ) :=
    if z.2 = 0 then coeff n (taylorSeries 0 (curry f z.1)) else f z / z.2^n
  have off (z) (hz : HolAt f z) (ne : z.2 ≠ 0) : HolAt g z :=
    (hz.div (regAt_snd.pow _) (pow_ne_zero n ne)).congr
      ((continuousAt_snd.eventually_ne ne).mono fun _ h => (ite_eq_right h).symm)
  have good : HolAt g (d,0) := by
    apply joint'
    · exact eventually_nhdsWithin_iff.mpr
        (((continuousAt_const.prodMk_nhds continuousAt_id).eventually
          (hf.hol d).eventually).mono fun _ => off _)
    filter_upwards [(hf.hol d).eventually] with ⟨d,q⟩ k
    rcases eq_or_ne q 0 with rfl | ne
    · obtain ⟨a,ha,e,w⟩ := hf.vertical_div d n (h d)
      apply ha.congr
      filter_upwards [e] with q eq
      change a q = if q = 0 then _ else _
      split
      · rename_i h; subst q; exact w.symm
      · rw [eq,mul_div_cancel_left₀ _ (pow_ne_zero _ (by assumption))]
    · exact holAt_iff.mp ((off _ k ne).comp (regAt_const.prodMk regAt_id))
  rw [← show g (d,0) = _ from ite_eq_left rfl]
  apply (good.continuousAt.tendsto.mono_left (tip_le d)).congr'
  exact (tip_ne d).mono fun _ h => ite_eq_right h

end RegularSeries
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
