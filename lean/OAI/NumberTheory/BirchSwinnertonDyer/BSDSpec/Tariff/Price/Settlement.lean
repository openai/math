module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.CutAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Convoy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting

/-!
# News about the AV product; passage to law and tail from logarithmic asymptotic
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open BSD.Sonar Cut
open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
variable {A B : Points K}

lemma av_scale (h : A.IsAV) : 0 < scale A := (sharp.setup h).2.1

private lemma av_product (h : A.IsAV) : ∀ y, 0 < product A y := (sharp.setup h).2.2.1

private lemma av_thin (h : A.IsAV) :
    ∃ s : Set ℝ, volume s ≠ ⊤ ∧ Tendsto (ratio A) (atTop ⊓ 𝓟 sᶜ) (𝓝 1) := by
  obtain ⟨s,j,k⟩ := (sharp.tail h).2
  have t : Tendsto (fun y => log y ^ 2 / y) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero
  exact ⟨s,j,by simpa using (k.trans_tendsto (t.mono_left inf_le_left)).add_const 1⟩

private def fair : Filter ℝ := atTop ⊓ volume.cofinite

private theorem fair_ne : fair.NeBot := by
  apply inf_neBot_iff.mpr
  intro s hs t ht
  obtain ⟨a,h⟩ := mem_atTop_sets.1 hs
  by_contra e
  have : Set.Ici a ⊆ tᶜ := fun _ hx hy => e ⟨_,h _ hx,hy⟩
  simpa using (measure_mono this).trans_lt (Measure.mem_cofinite.mp ht)

private lemma log_fair (h : A.IsAV) :
    Tendsto (fun y => log (product A y) - A.rank * log y) fair (𝓝 (log (scale A))) := by
  obtain ⟨s,j,k⟩ := av_thin h
  have t : fair ≤ atTop ⊓ 𝓟 sᶜ :=
    inf_le_inf le_rfl (le_principal_iff.mpr (Measure.compl_mem_cofinite.mpr j.lt_top))
  have u := ((k.mono_left t).log one_ne_zero).add_const (log (scale A))
  rw [log_one, zero_add] at u
  apply u.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono (show fair ≤ atTop from inf_le_left)]
    with y hy
  rw [ratio, log_div (av_product h y).ne' (mul_pos (av_scale h) (pow_pos hy _)).ne',
    log_mul (av_scale h).ne' (pow_pos hy _).ne', log_pow]
  ring

private lemma slope (h : A.IsAV) :
    Tendsto (fun y => log (product A y) / log y) fair (𝓝 (A.rank : ℝ)) := by
  have t : fair ≤ atTop := inf_le_left
  have u := ((log_fair h).div_atTop (tendsto_log_atTop.mono_left t)).add_const (A.rank:ℝ)
  rw [zero_add] at u
  apply u.congr'
  filter_upwards [(eventually_gt_atTop 1).filter_mono t] with y hy
  rw [sub_div,mul_div_cancel_right₀ _ (log_pos hy).ne',sub_add_cancel]

theorem norm_iso (h : A.IsAV) (j : B.IsAV) (i : A.Isogenous B) (v) :
    A.normalized v 1 = B.normalized v 1 := by
  apply Complex.ofReal_injective
  rw [h.normalized_one,j.normalized_one,euler_eq h j i]

theorem isogeny (h : A.IsAV) (j : B.IsAV) (i : A.Isogenous B) :
    A.euler = B.euler ∧ product A = product B ∧ A.rank = B.rank ∧ scale A = scale B := by
  have := fair_ne
  have eq : product A = product B := by unfold product; simp_rw [norm_iso h j i]
  have r : (A.rank:ℝ) = B.rank :=
    tendsto_nhds_unique (slope h) (by rw [eq]; exact slope j)
  refine ⟨euler_eq h j i,eq,by exact_mod_cast r,log_injOn_pos (av_scale h) (av_scale j) ?_⟩
  exact tendsto_nhds_unique (log_fair h) (by rw [eq,r]; exact log_fair j)

theorem dim_zero (h : A.IsAV) (d : A.dim = 0) :
    product A = 1 ∧ A.rank = 0 ∧ scale A = 1 := by
  have f v : A.normalized v 1 = 1 := by
    apply Complex.ofReal_injective
    have k := h.counted.shape.degree v
    rw [d,mul_zero,Nat.le_zero] at k
    rw [h.normalized_one,Polynomial.eq_C_of_natDegree_eq_zero k,h.counted.shape.coeff]
    simp
  have e : product A = 1 := by ext; simp [product,f]
  have := fair_ne
  have r : (A.rank:ℝ) = 0 := tendsto_nhds_unique (slope h) (by simp [e])
  refine ⟨e,by exact_mod_cast r,log_injOn_pos (av_scale h) (show (0:ℝ)<1 from zero_lt_one) ?_⟩
  exact tendsto_nhds_unique (log_fair h) (by simp [e,r])

/-! ## Product asymptotic follows from log comparison -/

private lemma drifts {f : ℝ → ℝ} (h : Cools f) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto (fun y => y * f y) atTop (𝓝 0) ∧
    Cools (fun y => exp (f y) - 1) := by
  obtain ⟨η,p,b⟩ := h
  have t := b.trans_tendsto (by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 η p)
  refine ⟨t,((Asymptotics.isBigO_refl _ _).mul b).trans_tendsto ?_,η,p,
    (Asymptotics.IsBigO.of_bound 2 ?_).trans b⟩
  · simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 η p
  · filter_upwards [t.abs.eventually (ge_mem_nhds (by simp : |(0:ℝ)| < 1))]
      with y hy using abs_exp_sub_one_le hy

variable {T : Finset (FinitePrime K)} {δ : FinitePrime K → ℝ} {m : ℤ} {C : ℝ}

lemma off_pos (p : ∀ v ∉ T, 0 < δ v) (v) : 0 < off T δ v := by
  unfold off
  split
  · exact zero_lt_one
  · exact p v (by assumption)

@[expose] def level (v : FinitePrime K) : ℝ := log (q v)

lemma levels (K : Type) [Field K] [NumberField K] :
    Ladder (level (K:=K)) :=
  ladder_prime K

lemma subtotal_exp (p : ∀ v ∉ T, 0 < δ v) :
    subtotal T δ = fun y => exp (front level (fun v => log (off T δ v)) y) :=
  funext fun y => prod_front (off_pos p) y

lemma log_product (h : A.IsAV) (y) :
    log (product A y) = front level (fun v => log (A.normalized v 1)) y := by
  rw [product,prod_front (fun v => h.normalized_pos v one_pos),log_exp]
  rfl

section
variable (h : A.IsAV) (p : ∀ v ∉ T, 0 < δ v) (c : 0 < C)
include p

private lemma subtotal_pos (y) : 0 < subtotal T δ y := by rw [subtotal_exp p]; positivity

private lemma measurable : Measurable (fluctuation T δ A m C) := by
  have : Measurable (subtotal T δ) := by
    rw [subtotal_exp p]
    exact ((levels K).measurable_front _).exp
  unfold fluctuation centered
  fun_prop

include c

private lemma centered_pos {y : ℝ} (hy : 0 < y) : 0 < centered T δ A m C y :=
  div_pos (subtotal_pos p y) (by positivity)

private lemma log_centered {y : ℝ} (hy : 0 < y) :
    log (centered T δ A m C y) =
      log (subtotal T δ y) - (log C + (A.rank - (m:ℝ)) * log y) := by
  rw [centered,log_div (subtotal_pos p y).ne' (by positivity),
    log_mul c.ne' (by positivity), log_zpow]
  push_cast
  rfl

private lemma bounded (b : ℝ) :
    ∃ D, ∀ y ∈ Set.Icc 1 b, ‖fluctuation T δ A m C y‖ ≤ D := by
  obtain ⟨D,k⟩ := (levels K).bounded_front (fun v => log (off T δ v)) b
  have u : ContinuousOn (fun y => log C + (A.rank - (m:ℝ)) * log y) (Set.Icc 1 b) := by
    fun_prop (disch := exact fun _ hy => (zero_lt_one.trans_le hy.1).ne')
  obtain ⟨E,j⟩ := isCompact_Icc.exists_bound_of_continuousOn u
  refine ⟨b*(D+E), fun y hy => ?_⟩
  have yp := zero_lt_one.trans_le hy.1
  rw [fluctuation, log_centered p c yp, subtotal_exp p,log_exp,
    norm_mul, Real.norm_of_nonneg yp.le]
  exact mul_le_mul hy.2 ((norm_sub_le ..).trans (add_le_add (k y hy.2) (j y hy)))
    (by positivity) (yp.le.trans hy.2)


include h

theorem settle
    (j : Cools fun y =>
      log (subtotal T δ y) - log (product A y) -
        (log C - log (scale A) + (-(m:ℝ)) * log y)) :
    Asymptotic T δ A m C := by
  let f y := log (centered T δ A m C y) - log (ratio A y)
  have e : Cools f := j.congr (by
    filter_upwards [eventually_gt_atTop 0] with y hy
    have := av_scale h
    unfold f
    rw [log_centered p c hy,ratio,log_div (av_product h y).ne' (by positivity),
      log_mul this.ne' (by positivity), log_pow]
    ring)
  obtain ⟨l,r,w⟩ := drifts e
  have u : Tendsto (fun y => exp (f y)) atTop (𝓝 1) := exp_zero ▸ l.rexp
  have x : Tendsto (fluctuation T δ A m C - error A) atTop (𝓝 0) := by
    simpa only [Pi.sub_def,error,fluctuation,f,mul_sub] using r
  obtain ⟨μ,hμ,-⟩ := (sharp.setup h).2.2.2
  have lees m hm := (early_ready h (m := m) hm).lees.perturb (measurable p) (bounded p c) x
  have a := early_ready h hμ
  have eq : centered T δ A m C =ᶠ[atTop] fun y => exp (f y) * ratio A y := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    unfold f
    rw [exp_sub,exp_log (a.ratio_pos hy),exp_log (centered_pos p c hy),
      div_mul_cancel₀ _ (a.ratio_pos hy).ne']
  refine ⟨c,subtotal_pos p, w.congr ?_, j, ?_,?_,?_,?_, fun _ hm =>
    (lees _ hm).reads.samples⟩
  · filter_upwards [eventually_gt_atTop 0,eq] with y hy ey
    rw [error,mul_div_cancel_left₀ _ hy.ne', exp_log (a.ratio_pos hy),ey,
      mul_div_cancel_right₀ _ (a.ratio_pos hy).ne']
  · constructor
    · intro t
      have b := (t.congr' eq).div u one_ne_zero
      simpa [Pi.div_def, exp_ne_zero] using b
    · intro t
      simpa using (u.mul t).congr' eq.symm
  · intro h0
    obtain ⟨bp,br,bs⟩ := dim_zero h h0
    exact w.congr (eq.mono (fun y ey => by simp [ey,ratio,bp,br,bs]))
  · obtain ⟨s,i,t⟩ := av_thin h
    refine ⟨s,i,?_⟩
    simpa using ((u.mono_left inf_le_left).mul t).congr' (eq.symm.filter_mono inf_le_left)
  · exact ((lees _ hμ).gust a.taut).tail

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
