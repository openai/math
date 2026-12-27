module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries
open Set Filter Topology Metric
open scoped PowerSeries
open Interp
variable {r R m A B : ℝ}

section
open Real BSD.Ad.RS

lemma charge {f : ℂ → ℝ} (hr : 0 < r)
    (h : SubOn f (closedBall 0 (2*r))) (hb : ∀ z ∈ sphere 0 (2*r), f z ≤ 0)
    {x : ℂ} (hx : ‖x‖ ≤ r) :
    3 * f x ≤ circleAverage f 0 (2*r) := by
  have hy : x ∈ ball 0 (2*r) := mem_ball_zero_iff.mpr (by linarith)
  have hc := h.continuousOn.mono sphere_subset_closedBall
  have hm := (h.mono ball_subset_closedBall).le_poisson h.continuousOn hc
    (fun _ _ => le_rfl) (ball_subset_closedBall hy)
  rw [Poisson.real_extend hc hy] at hm
  refine (mul_le_mul_of_nonneg_left hm (by norm_num)).trans ?_
  have hp : 0 ≤ 2*r := by positivity
  rw [← smul_eq_mul, ← circleAverage_fun_smul]
  have hc' := (continuousOn_const (c := (3:ℝ))).smul ((Poisson.ker_continuousOn hy).mul hc)
  refine circleAverage_mono (hc'.circleIntegrable hp) (hc.circleIntegrable hp) ?_
  rw [abs_of_nonneg hp]
  intro z hz
  have hk : 1/3 ≤ poissonKernel 0 x z := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    rw [Function.comp_apply,herglotzRieszKernel_def]
    refine (le_re_herglotzRieszKernel hz hy).trans' ?_
    rw [sub_zero,le_div_iff₀ (by positivity)]
    linarith
  rw [smul_eq_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonpos_right (by linarith : 1 ≤ 3 * poissonKernel 0 x z)
    (hb z hz)).trans (one_mul _).le

lemma logSub {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hm : 0 < m) :
    SubAt (fun w => log (max m ‖f w‖)) z := by
  by_cases hz : f z = 0
  · refine (subAt_const (r := log m)).congr ?_
    filter_upwards [hf.continuousAt.norm.eventually
      (gt_mem_nhds (by simpa [hz] using hm : ‖f z‖ < m))] with w hw
    exact congrArg log (max_eq_left (le_of_lt hw)).symm
  refine ((subAt_const (r := log m)).max ((holAt_complex.mpr hf).log_norm hz).subAt).congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hz] with w hw
  rcases le_total m ‖f w‖ with h|h
  · rw [max_eq_right h,max_eq_right (log_le_log hm h)]
  · rw [max_eq_left h,max_eq_left (log_le_log (norm_pos_iff.mpr hw) h)]

def cost (A m : ℝ) (f : ℂ → ℂ) (z : ℂ) := log (max m ‖f z‖) - log A

lemma bill {f : ℂ → ℂ} (hr : 0 < r) (hm : 0 < m) {e : ℝ} (he : 0 < e) (heA : e ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (2*r)))
    (hb : ∀ z ∈ sphere 0 (2*r), ‖f z‖ ≤ A)
    {x : ℂ} (hx : ‖x‖ ≤ r) (hx' : m ≤ ‖f x‖) :
    CircleIntegrable (cost A e f) 0 (2*r) ∧
      3 * (log m - log A) ≤ circleAverage (cost A e f) 0 (2*r) := by
  have hc : SubOn (cost A e f) (closedBall 0 (2*r)) :=
    fun z hz => (logSub (hf z hz) he).fun_sub harmAt_const
  refine ⟨(hc.continuousOn.mono sphere_subset_closedBall).circleIntegrable (by positivity),?_⟩
  have hb' (z) (hz : z ∈ sphere 0 (2*r)) : cost A e f z ≤ 0 :=
    sub_nonpos.mpr (log_le_log (by positivity) (max_le heA (hb z hz)))
  refine (charge hr hc hb' hx).trans' ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (log_le_log hm (hx'.trans (le_max_right ..))) _) (by norm_num)

lemma duo {f g : ℂ → ℂ} (hr : 0 < r) (hm : 0 < m) (hA : 0 < A) (hB : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (2*r))) (hg : AnalyticOnNhd ℂ g (closedBall 0 (2*r)))
    (h : ∀ z ∈ sphere 0 (2*r), ‖f z‖ ≤ A ∧ ‖g z‖ ≤ A ∧ ‖f z‖*‖g z‖ ≤ B)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hx' : m ≤ ‖f x‖) (hy' : m ≤ ‖g y‖) :
    m^6 ≤ A^4 * B := by
  rw [← div_le_iff₀' (by positivity)]
  refine le_of_forall_gt_imp_ge_of_dense fun V hV => ?_
  have hv := hB.trans_lt hV
  let e := min A (V/A)
  have he : 0 < e := by unfold e; positivity
  have heA : e ≤ A := min_le_left ..
  have heV : e * A ≤ V := (le_div_iff₀ hA).mp (min_le_right ..)
  obtain ⟨hfi,hfc⟩ := bill hr hm he heA hf (fun z hz => (h z hz).1) hx hx'
  obtain ⟨hgi,hgc⟩ := bill hr hm he heA hg (fun z hz => (h z hz).2.1) hy hy'
  have hfg := add_le_add hfc hgc
  rw [← circleAverage_fun_add hfi hgi] at hfg
  have hc : circleAverage (cost A e f + cost A e g) 0 (2*r) ≤ log V - log A - log A := by
    refine circleAverage_mono_on_of_le_circle (hfi.add hgi) ?_
    rw [abs_of_pos (by positivity)]
    intro z hz
    obtain ⟨a,b,c⟩ := h z hz
    simp only [Pi.add_apply,cost]
    have d : max e ‖f z‖ * max e ‖g z‖ ≤ V := by
      rw [max_mul_of_nonneg _ _ (by positivity)]
      refine max_le ((mul_le_mul_of_nonneg_left (max_le heA b) he.le).trans heV) ?_
      rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
      refine max_le ?_ (c.trans hV.le)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left a he.le).trans heV
    have l := log_le_log (by positivity) d
    rw [log_mul (by positivity) (by positivity)] at l
    linarith only [l]
  rw [← log_le_log_iff (by positivity) hv, log_div (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [hfg.trans hc]

end

open FormalMultilinearSeries in
lemma render (hr : 0 < r) (hrs : 2*r < R)
    (f : DiskSeries ℂ R) (hf : Bound f.val R A) (i : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall 0 (2*r)) ∧
      (∀ z hz, F z = eval z hz f) ∧
      ∃ x : ℂ, ‖x‖ ≤ r ∧ ‖(f.val).coeff i‖ * r^i ≤ ‖F x‖ := by
  let p := ofScalars ℂ (fun j => (f.val).coeff j)
  have hR : 0 < R := by linarith
  let s : NNReal := ⟨R,hR.le⟩
  have hps : (s : ENNReal) ≤ p.radius :=
    p.le_radius_of_bound A fun j => by rw [ofScalars_norm]; exact hf.norm_coeff_le_mul hR.le j
  have hs : (0 : ENNReal) < s := by exact_mod_cast (hR : 0 < (s:ℝ))
  have hp := (p.hasFPowerSeriesOnBall (hs.trans_le hps)).mono hs hps
  have ha : AnalyticOnNhd ℂ p.sum (closedBall 0 (2*r)) :=
    hp.analyticOnNhd.mono (by rw [eball_coe]; exact closedBall_subset_ball hrs)
  refine ⟨p.sum,ha,fun z hz => ?_,?_⟩
  · simp only [FormalMultilinearSeries.sum,p,ofScalars_apply_eq,smul_eq_mul,eval_apply]
  replace ha := ha.mono (closedBall_subset_closedBall (by linarith : r ≤ 2*r))
  obtain ⟨x,hx,h⟩ := (isCompact_closedBall ..).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) ha.continuousOn.norm
  refine ⟨x,mem_closedBall_zero_iff.mp hx,?_⟩
  have he : (Interp.taylor 0 p.sum).coeff i = (f.val).coeff i := by
    rw [coeff_taylor,iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul,ofScalars_apply_eq]
    simp [Nat.factorial_ne_zero]
  rw [← he, ← le_div_iff₀ (by positivity)]
  exact norm_coeff_taylor hr ha (fun _ hz => h hz) i

variable {K : Type*} [NormedField K]

section
variable [IsUltrametricDist K]

lemma spike {ι : Type*} {s : Finset ι} {i : ι} (f : ι → K) (hi : i ∈ s) (hp : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  have he : ‖∑ j ∈ s.erase i, f j‖ < ‖f i‖ := by
    rcases (s.erase i).eq_empty_or_nonempty with he|hn
    · simpa [he] using hp
    refine (hn.norm_sum_le_sup'_norm f).trans_lt ?_
    rw [Finset.sup'_lt_iff]
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact h j hj hne
  rw [← Finset.add_sum_erase s f hi, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he.ne',
    max_eq_left he.le]

lemma gauss {f g : K⟦X⟧} (hr : 0 < r) (hrs : r < R)
    (hf : Bound f R A) (h : Bound (f*g) R B)
    (he : ∀ i, ‖g.coeff i‖ = ‖f.coeff i‖)
    (i : ℕ) (hi : 0 < ‖f.coeff i‖ * r^i) :
    (‖f.coeff i‖ * r^i)^2 ≤ B := by
  classical
  let c j := ‖f.coeff j‖ * r^j
  have hc (j) : 0 ≤ c j := by unfold c; positivity
  have hx : ∃ j, ∀ k, c k ≤ c j := by
    refine continuous_of_discreteTopology.exists_forall_ge' i ?_
    rw [cocompact_eq_cofinite]
    exact (hf.converges hr.le hrs).tendsto_cofinite_zero.eventually (ge_mem_nhds hi)
  let j := Nat.find hx
  have hj : ∀ k, c k ≤ c j := Nat.find_spec hx
  have hpos := hi.trans_le (hj i)
  have hk {k} (hk : k < j) : c k < c j :=
    lt_of_not_ge fun hn => Nat.find_min hx hk (fun ℓ => (hj ℓ).trans hn)
  let y (v : ℕ × ℕ) := f.coeff v.1 * g.coeff v.2
  have Y {a b} (hab : a+b = j+j) : ‖y (a,b)‖ * r^(j+j) = c a * c b := by
    simp only [y,norm_mul,he,c, ← hab,pow_add]; ring
  have hY := Y (a := j) (b := j) rfl
  have hp := (mul_pos hpos hpos).trans_le hY.ge
  refine (pow_le_pow_left₀ (hc i) (hj i) 2).trans ?_
  rw [sq, ← hY, ← spike y (s := Finset.antidiagonal (j+j)) (by simp)
    (pos_of_mul_pos_left hp (by positivity))]
  · simpa [PowerSeries.coeff_mul,y] using (h.mono hrs.le).norm_coeff_le_mul hr.le (j+j)
  · rintro ⟨a,b⟩ hab hn
    have e : a+b = j+j := Finset.mem_antidiagonal.mp hab
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hr.le (j+j))
    rw [Y e,hY]
    rcases lt_or_ge a j with ha|ha
    · exact mul_lt_mul_of_nonneg_of_pos (hk ha) (hj b) (hc a) hpos
    · exact mul_lt_mul_of_nonneg_of_pos' (hj a) (hk (by simp only [ne_eq,Prod.mk.injEq] at hn; omega))
        (hc b) hpos

end

lemma transfer (hn : ¬ IsUltrametricDist K)
    {f : K⟦X⟧} {g : ℂ⟦X⟧} (hf : Bound f R A) (h : ∀ i, ‖g.coeff i‖ = ‖f.coeff i‖) :
    Bound g R A := by
  intro n
  refine (size_le_sum ..).trans ((hf n).trans' ?_)
  rw [size_arch hn]
  simp only [h,le_refl]

/-- Quantitative product detection. -/
public theorem detector [RegularField K] (hr : 0 < r) (hrs : r < R)
    (ha : ¬ IsUltrametricDist K → 2*r < R)
    {f g : K⟦X⟧} (hf : Bound f R A) (h : Bound (f*g) R B)
    (he : ∀ i, ‖g.coeff i‖ = ‖f.coeff i‖) (i : ℕ) :
    (‖f.coeff i‖ * r^i)^6 ≤ A^4 * B := by
  have hb := h.nonneg
  rcases (show 0 ≤ ‖f.coeff i‖ * r^i by positivity).eq_or_lt with hi|hi
  · rw [← hi,zero_pow (by decide)]
    positivity
  have hia := (hf.mono hrs.le).norm_coeff_le_mul hr.le i
  have hA := hi.trans_le hia
  by_cases hn : IsUltrametricDist K
  · rw [show 6 = 4 + 2 from rfl,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hi.le hia 4) (gauss hr hrs hf h he i hi)
      (by positivity) (by positivity)
  obtain ⟨σ,hσ⟩ := RegularField.either.resolve_left hn
  have ep (p : K⟦X⟧) (j) : ‖(p.map σ).coeff j‖ = ‖p.coeff j‖ := by
    rw [PowerSeries.coeff_map,hσ]
  have eq (j) : ‖(g.map σ).coeff j‖ = ‖f.coeff j‖ := (ep g j).trans (he j)
  let p : DiskSeries ℂ R := ⟨_,(transfer hn hf (ep f)).converges⟩
  let q : DiskSeries ℂ R := ⟨_,(transfer hn hf eq).converges⟩
  have hp : Bound p.val R A := transfer hn hf (ep f)
  have hq : Bound q.val R A := transfer hn hf eq
  have hpq : Bound (val (p*q)) R B := by
    rw [map_mul]
    change Bound (f.map σ * g.map σ) R B
    rw [← map_mul]
    exact transfer hn h (ep _)
  obtain ⟨F,hF,eF,x,hx,hx'⟩ := render hr (ha hn) p hp i
  obtain ⟨G,hG,eG,y,hy,hy'⟩ := render hr (ha hn) q hq i
  refine duo hr hi hA hb hF hG ?_ hx hy (by rw [← ep f]; exact hx') (by rw [← eq]; exact hy')
  intro z hz
  have hz' : ‖z‖ < R := (mem_sphere_zero_iff_norm.mp hz).trans_lt (ha hn)
  rw [eF z hz',eG z hz', ← norm_mul, ← map_mul]
  exact ⟨hp.norm_eval_le _ hz'.le,hq.norm_eval_le _ hz'.le,hpq.norm_eval_le _ hz'.le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries
