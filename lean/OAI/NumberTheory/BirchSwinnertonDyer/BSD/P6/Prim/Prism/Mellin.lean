module
public import Mathlib.Analysis.MellinTransform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Heat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Regularized Mellin integral for Epstein zeta

Subtract `density / t` for `t ≤ 1`. Continue jointly in `s,z,w`. Computes `z`
derivative `jet` and Laplacian (`w` derivative thereof).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Real Topology

variable [Weft]

private def body (omit0 : Bool) (p : V) (t : ℝ) : ℂ :=
  (t:ℂ) ^ (p.1 - 1) * if t ≤ 1 then heat (t,p.2) - ((density:ℂ) * (t:ℂ)⁻¹) else high omit0 (t,p.2)

private def bodyZ (omit0 : Bool) (p : V) (t : ℝ) : ℂ :=
  (t:ℂ) ^ (p.1 - 1) * (heatZ (t,p.2) -
    (if omit0 ∧ 1 < t then sparkZ (t,p.2) 0 else 0))

def regular (p : V) := ∫ t in Ioi (0:ℝ), body false p t
private def excision (omit0 : Bool) (p : V) := ∫ t in Ioi (0:ℝ), bodyZ omit0 p t
def jet (p : V) := excision false p

variable {omit0 : Bool} {p : V}

private lemma envelope (g : Good omit0 p.2) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ q in 𝓝 p, ∀ t : ℝ, 0 < t → ‖body omit0 q t‖ ≤ f t := by
  obtain ⟨e,ep,c,l⟩ := low_decay p.2
  obtain ⟨d,dp,a,h⟩ := high_decay g
  let R := |p.1.re| + 3
  have Rp : 0 < R := by unfold R; positivity
  let low (t : ℝ) := (t⁻¹)^R * Real.exp (-e * t⁻¹) * c
  let topf (t : ℝ) := t^R * Real.exp (-d * t) * a
  have lt : Tendsto low (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using! ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero R e ep).comp
      tendsto_inv_nhdsGT_zero).mul_const c
  have tt : Tendsto topf atTop (𝓝 0) := by
    simpa only [zero_mul] using! (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero R d dp).mul_const a
  refine ⟨fun t => if t ≤ 1 then low t else topf t, ?_, tt.congr' ?_, lt.congr' ?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
    apply IntegrableOn.union
    · have cl : ContinuousOn low (Ici 0) := by
        intro t ht
        rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl|hp
        · apply continuousWithinAt_Ioi_iff_Ici.mp
          norm_num [ContinuousWithinAt,low,Real.zero_rpow Rp.ne',-neg_mul]
          exact lt
        · apply ContinuousAt.continuousWithinAt
          unfold low
          fun_prop (disch := positivity)
      have il := (cl.mono (show Icc 0 1 ⊆ _ from Icc_subset_Ici_self)).integrableOn_Icc (μ := volume)
      exact ((il.mono_set Ioc_subset_Icc_self).congr_fun
        (fun t ht => (_root_.ite_eq_left ht.2).symm) measurableSet_Ioc)
    · have it := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := R) (by linarith)
        (p := 1) zero_lt_one dp).mul_const a
      simp_rw [Real.rpow_one] at it
      exact ((IntegrableOn.mono_set it (Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun t ht => (_root_.ite_eq_right (not_le_of_gt (show 1 < t from ht))).symm) measurableSet_Ioi)
  · filter_upwards [eventually_gt_atTop 1] with t ht using (_root_.ite_eq_right ht.not_ge).symm
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
      with t ht using (_root_.ite_eq_left ht).symm
  · have near := (continuous_re.comp continuous_fst).continuousAt (x := p)
    filter_upwards [continuous_snd.continuousAt.eventually h,
      continuous_snd.continuousAt.eventually l,
      near.eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))] with q H L r t ht
    change p.1.re-1 < q.1.re ∧ q.1.re < p.1.re+1 at r
    rw [body,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re]
    split_ifs with e
    · have b : -R + 1 ≤ q.1.re - 1 := by unfold R; linarith [neg_le_abs p.1.re]
      refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht e b) (L t ⟨ht,e⟩)
        (norm_nonneg _) (by positivity)).trans ?_
      unfold low
      rw [Real.rpow_add_one ht.ne',Real.rpow_neg ht.le,Real.inv_rpow ht.le]
      apply le_of_eq
      field_simp
    · have b : q.1.re-1 ≤ R := by unfold R; linarith [le_abs_self p.1.re]
      have e' : 1 < t := not_le.mp e
      unfold topf
      rw [mul_assoc]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le e'.le b) (H t e')
        (norm_nonneg _) (by positivity)

private lemma body_meas (omit0 : Bool) (p : V) :
    AEStronglyMeasurable (body omit0 p) (volume.restrict (Ioi 0)) := by
  have lift (f : V → ℂ) (a : ∀ q : V, 0 < q.1.re → AnalyticAt ℂ f q) :
      AEStronglyMeasurable (fun t : ℝ => f (t,p.2)) (volume.restrict (Ioi 0)) := by
    have c : ContinuousOn (fun t : ℝ => f (t,p.2)) (Ioi 0) :=
      fun t ht => ((a _ (show 0 < (t:ℂ).re by rw [ofReal_re]; exact ht)).continuousAt.comp
        (f := fun t : ℝ => ((t:ℂ),p.2)) (by fun_prop)).continuousWithinAt
    exact c.aestronglyMeasurable measurableSet_Ioi
  have lo := lift heat (fun _ => heat_analytic)
  have hi := lift (high omit0) (by
    intro q hq
    cases omit0
    · exact (heat_analytic hq).sub analyticAt_const
    · exact (heat_analytic hq).sub (spark_analytic _ _))
  unfold body
  apply AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  refine AEStronglyMeasurable.piecewise (s := Iic 1) measurableSet_Iic
    ((lo.sub (show Measurable (fun t : ℝ => ((density:ℂ) * (t:ℂ)⁻¹)) by fun_prop).aestronglyMeasurable).restrict)
    hi.restrict

attribute [local fun_prop] analyticAt_fst analyticAt_snd
private lemma clean (g : Good omit0 p.2) :
    Clean (volume.restrict (Ioi 0)) (body omit0) p := by
  obtain ⟨f,i,-,-,b⟩ := envelope g
  refine ⟨_,b,fun q _ => body_meas _ q,_,i,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q hq
  change 0 < t at ht
  refine ⟨?_,hq _ ht⟩
  have b : AnalyticAt ℂ (fun r : V => ((t:ℂ),r.2)) q := by fun_prop
  have a : AnalyticAt ℂ (fun r : V => heat (t,r.2)) q :=
    (heat_analytic (p := (t,q.2)) (by simpa)).comp (f := fun r : V => ((t:ℂ),r.2)) b
  have k : AnalyticAt ℂ (fun r : V => (t:ℂ) ^ (r.1 - 1)) q := by
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne')]
    fun_prop
  apply k.mul
  unfold high
  split_ifs
  · exact a.sub analyticAt_const
  · exact a.sub ((spark_analytic 0 _).comp (f := fun r : V => ((t:ℂ),r.2)) b)
  · exact a.sub analyticAt_const

private lemma body_dZ (omit0 : Bool) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ∀ q,
      HasLineDerivAt ℂ (body omit0 · t) (bodyZ omit0 q t) q vZ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q
  change 0 < t at ht
  have d := heat_dZ (p := (t,q.2)) (by simpa)
  have k := spark_dZ 0 (t,q.2)
  unfold HasLineDerivAt at *
  have align (a : ℂ) :
      ((t:ℂ),q.2) + a • vZ = ((t:ℂ), (q + a • vZ).2) := by
    rcases q with ⟨s,z,w⟩
    simp [vZ]
  simp_rw [align] at d k
  have fst (a : ℂ) : (q + a • vZ).1 = q.1 := by simp [vZ]
  simp_rw [body,bodyZ,high,fst]
  apply HasDerivAt.const_mul
  rcases le_or_gt t 1 with h|h
  · simpa [h,h.not_gt] using d.sub_const (((density:ℂ) * (t:ℂ)⁻¹))
  cases omit0
  · simpa [h.not_ge] using d
  · simpa [h,h.not_ge] using d.fun_sub k

private lemma cleanZ (g : Good omit0 p.2) :
    Clean (volume.restrict (Ioi 0)) (bodyZ omit0) p :=
  (clean g).step (body_dZ omit0)

lemma regular_analytic (g : Good false p.2) : AnalyticAt ℂ regular p :=
  (clean g).analyticAt

lemma jet_analytic (g : Good false p.2) : AnalyticAt ℂ jet p :=
  (cleanZ g).analyticAt

lemma regular_dZ (g : Good false p.2) : HasLineDerivAt ℂ regular (jet p) p vZ :=
  (clean g).derivative (body_dZ false)

private def bodyW (p : V) (t : ℝ) : ℂ :=
  (t:ℂ) ^ (p.1 - 1) * (-π * t * (heat (t,p.2) + t * heatT (t,p.2)))

private lemma body_dW :
    ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ∀ q,
      HasLineDerivAt ℂ (bodyZ false · t) (bodyW q t) q vW := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q
  change 0 < t at ht
  have d := heat_dW (p := (t,q.2)) (by simpa)
  rcases q with ⟨s,z,w⟩
  unfold HasLineDerivAt at *
  simpa [vW,bodyZ,bodyW] using d.const_mul ((t:ℂ) ^ (s-1))

omit [Weft] in
private lemma jump {lo hi df : ℝ → ℂ}
    (integ : IntegrableOn df (Ioi 0))
    (dlo : ∀ t ∈ Ioc 0 1, HasDerivAt lo (df t) t)
    (dhi : ∀ t ∈ Ioi 1, HasDerivAt hi (df t) t)
    (cont : ContinuousAt hi 1)
    (a : Tendsto lo (𝓝[>] 0) (𝓝 0))
    (b : Tendsto hi atTop (𝓝 0)) :
    ∫ t in Ioi (0:ℝ), df t = lo 1 - hi 1 := by
  have il := integ.mono_set (show Ioc 0 1 ⊆ _ from Ioc_subset_Ioi_self)
  have ih := integ.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num), setIntegral_union _ measurableSet_Ioi il ih]
  · rw [integral_Ioi_of_hasDerivAt_of_tendsto cont.continuousWithinAt dhi ih b,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
        (fun t h => dlo _ (Ioo_subset_Ioc_self h))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr il)
        a (dlo 1 (by simp)).continuousAt.continuousWithinAt]
    ring
  · exact disjoint_left.mpr fun _ h e => not_lt_of_ge h.2 e

private lemma poisson_id (s : ℂ) (u : ℂ × ℂ) (g : Good false u) :
    ∫ t in Ioi (0:ℝ), bodyW (s,u) t = π * (density + s * regular (s+1,u)) := by
  let P (c : ℂ) (t : ℝ) := (t:ℂ) ^ (s+1) * heat (t,u) - c * (t:ℂ)^s
  let F (t : ℝ) := s * body false (s+1,u) t - bodyW (s,u) t / π
  have cp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have pow (t : ℝ) (h : 0 < t) (x : ℂ) :
      HasDerivAt (fun t : ℝ => (t:ℂ) ^ x) (x * (t:ℂ) ^ (x-1)) t := by
    apply HasDerivAt.comp_ofReal (e := fun z => z ^ x)
    simpa using ((hasDerivAt_id' (t:ℂ)).cpow_const (c := x) (Or.inl (by simpa)))
  have diff (t : ℝ) (h : 0 < t) (c : ℂ) :=
    ((pow t h (s+1)).mul (heat_dT h u)).sub ((pow t h s).const_mul c)
  have dF (t : ℝ) (h : 0 < t) :
      HasDerivAt (P (if t ≤ 1 then (density:ℂ) else 0)) (F t) t := by
    have tn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.ne'
    convert! diff t h (if t ≤ 1 then (density:ℂ) else 0) using 1
    simp only [F,body,bodyW,high,Bool.false_eq_true, _root_.ite_false, sub_zero, add_sub_cancel_right]
    rw [cpow_add _ _ tn,cpow_sub _ _ tn,cpow_one]
    split_ifs <;> field_simp <;> ring
  have iZ := (clean (p := (s+1,u)) g).integrable
  have iW := ((cleanZ (p := (s,u)) g).step body_dW).integrable
  obtain ⟨f,-,lf,rf,hf⟩ := envelope (p := (s+1+1,u)) g
  have b (t : ℝ) (h : 0 < t) : ‖P (if t ≤ 1 then (density:ℂ) else 0) t‖ ≤ f t := by
    suffices P (if t ≤ 1 then (density:ℂ) else 0) t = body false (s+1+1,u) t by
      rw [this]
      exact hf.self_of_nhds _ h
    have tn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.ne'
    simp only [P,body,high,Bool.false_eq_true,_root_.ite_false,sub_zero,add_sub_cancel_right]
    rw [cpow_add _ _ tn,cpow_one]
    split_ifs <;> field_simp
    ring
  have J : ∫ t in Ioi (0:ℝ), F t = P density 1 - P 0 1 := by
    refine jump ((iZ.const_mul s).sub (iW.div_const _)) ?_ ?_
      (diff _ zero_lt_one _).continuousAt ?_ ?_
    · intro t ht
      simpa [ht.2] using! dF t ht.1
    · intro t ht
      simpa [not_le_of_gt (show 1 < t from ht)] using! dF t (zero_lt_one.trans ht)
    · refine squeeze_zero_norm' ?_ rf
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      simpa [ht.2] using b t ht.1
    · refine squeeze_zero_norm' ?_ lf
      filter_upwards [eventually_gt_atTop 1] with t ht
      simpa [ht.not_ge] using b t (zero_lt_one.trans ht)
  unfold F at J
  rw [integral_sub (iZ.const_mul _) (iW.div_const _),integral_const_mul,integral_div] at J
  simp [P] at J
  unfold regular
  field_simp at J
  linear_combination -J

/-- Heat equation integrated: completed Laplace identity for the Epstein zeta.
Here `jet` is the `z` derivative, so a further `w` derivative corresponds
on the diagonal to Laplacian divided by four. The RHS is
`π * s * (regular(s+1) + density/s)` with pole canceled. -/
lemma laplace (s : ℂ) (u : ℂ × ℂ) (g : Good false u) :
    HasLineDerivAt ℂ jet (π * (density + s * regular (s+1,u))) (s,u) vW := by
  rw [← poisson_id _ _ g]
  exact (cleanZ (p := (s,u)) g).derivative body_dW

@[expose] def allowed (z : ℂ) : Prop := ∀ l, z + pt l ≠ 0

lemma allowed.eventually {z : ℂ} (h : allowed z) : ∀ᶠ y in 𝓝 z, allowed y := by
  have c : ContinuousAt (fun y : ℂ => (y,conj y)) z := by fun_prop
  exact (c.eventually (good_diag.mpr h).eventually).mono fun y hy => good_diag.mp hy

lemma allowed_near : ∀ᶠ z in 𝓝[≠] (0:ℂ), allowed z := by
  have c : ContinuousAt (fun y : ℂ => (y,conj y)) 0 := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.eventually good_zero.eventually),
    self_mem_nhdsWithin] with z h nz
  apply good_diag.mp
  intro l _
  rcases eq_or_ne l 0 with rfl|hl
  · rw [freq_diag,show pt 0 = 0 by simp [pt],add_zero,ofReal_re]
    have : z ≠ 0 := nz
    positivity
  · exact h l (by simp [hl])

private lemma pole_eq (z : ℂ) (h : allowed z) :
    z * (jet (spoke 0 z) - excision true (spoke 0 z)) =
    - exp (-π * freq (z,conj z) 0) := by
  have h₁ := good_diag.mpr h
  have h₂ : Good true (z,conj z) := fun l _ => h₁ l (by simp)
  let a := -π * freq (z,conj z) 0
  have ha : a.re < 0 := by
    have := h₁ 0 (by simp)
    unfold a
    rw [neg_mul,neg_re,re_ofReal_mul]
    exact neg_neg_of_pos (mul_pos Real.pi_pos this)
  have na : a ≠ 0 := by intro e; rw [e] at ha; simp at ha
  unfold jet excision
  rw [← integral_sub (cleanZ (p := spoke 0 z) h₁).integrable (cleanZ h₂).integrable,
    ← integral_const_mul]
  have val : ∫ t in Ioi (0:ℝ), (Ioi (1:ℝ)).indicator (fun t => a * exp (a*t)) t =
      -exp a := by
    rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right zero_le_one,
      integral_const_mul,integral_exp_mul_complex_Ioi ha]
    simp [mul_div_cancel₀,na]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) val
  intro t ht
  have nt : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  simp only [bodyZ,spoke, Bool.false_eq_true, false_and,true_and,_root_.ite_false,indicator,
    mem_Ioi, sub_zero,zero_sub,cpow_neg,cpow_one]
  split_ifs
  · simp only [sparkZ,spark,a,freq,show pt 0 = 0 by simp [pt],map_zero,add_zero]
    field_simp
    ring
  · ring

lemma jet_pole :
    Tendsto (fun z => z * jet (spoke 0 z)) (𝓝[≠] (0:ℂ)) (𝓝 (-1)) := by
  let f (z : ℂ) := -exp (-π * freq (z,conj z) 0) + z * excision true (spoke 0 z)
  have a : ContinuousAt (fun z => excision true (spoke 0 z)) 0 :=
    (cleanZ (p := spoke 0 0) good_zero).analyticAt.continuousAt.comp
      (f := spoke 0) (by unfold spoke; fun_prop)
  have c : ContinuousAt f 0 := by unfold f freq; fun_prop
  have ef : f 0 = -1 := by simp [f,freq,pt]
  rw [← ef]
  exact (c.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (allowed_near.mono fun z h => by unfold f; rw [←pole_eq z h]; ring)

lemma regular_mellin {u : ℂ × ℂ} (g : Good false u) {s : ℂ} (hs : 1 < s.re) :
    regular (s,u) + density / (s-1) = mellin (fun t => heat (t,u)) s := by
  obtain ⟨i,h⟩ := hasMellin_cpow_Ioc (-1) (s := s) (by simp; linarith)
  rw [sub_eq_add_neg, ← mul_one_div (_:ℂ), ← h, regular,mellin,mellin,← integral_const_mul,
    ← integral_add (clean (p := (s,u)) g).integrable (i.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  simp only [body,indicator,mem_Ioc,ht,true_and,cpow_neg,cpow_one,smul_eq_mul]
  split_ifs
  · ring
  · simp [high]

lemma jet_mellin (u : ℂ × ℂ) (s : ℂ) :
    jet (s,u) = mellin (fun t => heatZ (t,u) / t) (s+1) := by
  unfold jet excision mellin
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have tp : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  simp [bodyZ,cpow_sub _ _ tp]
  ring

lemma regular_real (z : ℂ) : conj (regular (spoke 0 z)) = regular (spoke 0 z) := by
  rw [regular,← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have e : conj (heat (t,z,conj z)) = heat (t,z,conj z) := by
    rw [heat,← integral_conj]
    simp [spark,freq_diag,← exp_conj]
  change conj (body false _ t) = _
  simp only [body,spoke,high,Bool.false_eq_true,_root_.ite_false,sub_zero,zero_sub,cpow_neg,cpow_one]
  split_ifs <;> simp [e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
