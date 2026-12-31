module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.EnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Commute
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# The interior vector-field argument: integrated estimates

We localize the pointwise current to the region with a smooth cutoff
depending on `Q` and on the sector function. This allows the use of
full-space integrals only; the hypotheses on collar data and sector
geometry are used directly to control pointwise divergence terms.

We deduce smallness of the slice energy. The cutoff near the sector
edge may be arbitrarily sharp.

Next, by Sobolev on spatial patches contained in the region, we
obtain pointwise estimates. Finally we close the bootstrap. This
completes the energy argument; see
`Energy.estimate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped Ultra.Grow

open _root_.Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open _root_.Set MeasureTheory
open Real (smoothTransition)

/-! ## Integrated estimate

### Slice integration -/

lemma cont_Q {p : V 4} (hp : 0 < t p) : ContinuousAt Q p := by
  unfold Q dotProduct sp
  have ht := (diff_t (p := p)).continuousAt
  fun_prop (disch := exact hp.ne')

lemma outside_Q {a : ℝ} (ha : 0 < a) {x : V 3} (hx : a ≤ ‖x‖) :
    Q (tx a x) < 1 := by
  by_contra! h
  have hin := Inside.of_Q (by simpa) (lt_of_lt_of_le zero_lt_one h)
  simp only [Inside, t_tx, sp_tx] at hin
  exact hin.not_ge (hx.trans (norm_le_rad x))

def flux (F : V 4 → V 4) (a : ℝ) := ∫ x, F (tx a x) 0

structure Localized (F : V 4 → V 4) (a : ℝ) : Prop where
  time : 0 < a
  reg (x : V 3) : ContDiffAt ℝ 1 F (tx a x)
  vanish (p : V 4) : Q p < 1 → F p = 0

lemma pd_vanish {F : V 4 → V 4} {p : V 4}
    (h : ∀ᶠ y in 𝓝 p, F y = 0) (i : Fin 4) : pd i F p = 0 := by
  have he : F =ᶠ[𝓝 p] fun _ => 0 := h
  simp [pd, he.fderiv_eq]

lemma divg_vanish {F : V 4 → V 4} {p : V 4}
    (h : ∀ᶠ y in 𝓝 p, F y = 0) : divg F p = 0 := by
  simp [divg, pd_vanish h]

namespace Localized

variable {F : V 4 → V 4} {a : ℝ} (h : Localized F a)
include h

lemma ev_zero {x : V 3} (hx : a ≤ ‖x‖) : ∀ᶠ p in 𝓝 (tx a x), F p = 0 :=
  ((cont_Q (by simpa using h.time)).eventually (gt_mem_nhds (outside_Q h.time hx))).mono h.vanish

omit h in
private lemma integrable_aux {g : V 3 → ℝ} (hc : ∀ x, ContinuousAt g x)
    (hv : ∀ x, a ≤ ‖x‖ → g x = 0) : Integrable g := by
  refine (continuous_iff_continuousAt.mpr hc).integrable_of_hasCompactSupport ?_
  refine .of_support_subset_isCompact (isCompact_closedBall 0 a) ?_
  intro x hx
  simpa using le_of_lt (lt_of_not_ge fun hn => hx (hv x hn))

lemma integrable (i : Fin 4) : Integrable (fun x => F (tx a x) i) := by
  refine integrable_aux (a := a) (fun x => ?_)
    (fun x hx => by rw [(h.ev_zero hx).self_of_nhds]; rfl)
  exact (continuousAt_pi.mp (h.reg x).continuousAt i).comp (continuousAt_const.tx continuousAt_id)

lemma int_pd (i : Fin 4) : Integrable (fun x => pd i F (tx a x) i) := by
  refine integrable_aux (a := a) (fun x => ?_) (fun x hx => by rw [pd_vanish (h.ev_zero hx)]; rfl)
  exact (continuousAt_pi.mp ((h.reg x).pd (m := 0) i (by simp)).continuousAt i).comp
    (continuousAt_const.tx continuousAt_id)

lemma int_div : Integrable (fun x => divg F (tx a x)) :=
  integrable_finsetSum _ (fun i _ => h.int_pd i)

lemma integral_pd (i : Fin 3) : ∫ x, pd i.succ F (tx a x) i.succ = 0 := by
  let g := fun x => F (tx a x) i.succ
  have hr (x : V 3) := (contDiffAt_pi.mp (h.reg x) i.succ).differentiableAt one_ne_zero
  have hg (x) : DifferentiableAt ℝ g x :=
    (hr x).comp x ((differentiableAt_const _).tx differentiableAt_id)
  have he (x) : fderiv ℝ g x (Pi.single i 1) = pd i.succ F (tx a x) i.succ :=
    (pd_tx_right (hr x) i).trans (pd_apply ((h.reg x).differentiableAt one_ne_zero) _)
  simpa [he] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => 1) (g := g) (v := Pi.single i 1)
    (by simp) (by simpa [he] using h.int_pd i.succ) (by simpa using h.integrable i.succ)
    (fun _ _ => differentiableAt_const _) (fun x _ => hg x)

lemma balance : HasDerivAt (flux F) (∫ x, divg F (tx a x)) a := by
  unfold divg
  rw [integral_finsetSum _ (fun i _ => h.int_pd i), Fin.sum_univ_succ]
  simp only [h.integral_pd, Finset.sum_const_zero, add_zero]
  have hd := hasDerivAt_setIntegral_compact (μ := volume)
    (f := fun a x => F (tx a x) 0) (x := a) (isCompact_closedBall 0 (a+1))
    (fun x _ => (contDiffAt_pi.mp (h.reg x) 0).comp (f := fun p => tx p.1 p.2) (a,x)
      (contDiffAt_fst.tx contDiffAt_snd))
  have he (x : V 3) : deriv (fun w => F (tx w x) 0) a = pd 0 F (tx a x) 0 :=
    (hasDerivAt_tx_left ((contDiffAt_pi.mp (h.reg x) 0).differentiableAt one_ne_zero)).deriv.trans
      (pd_apply ((h.reg x).differentiableAt one_ne_zero) _)
  simp only [he] at hd
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hd
  · refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h.time (show a < a+1 by simp)] with b hb
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp at hx
    rw [h.vanish _ (outside_Q hb.1 (hb.2.trans hx).le)]
    rfl
  · intro x hx
    simp at hx
    rw [pd_vanish (h.ev_zero (by linarith))]
    rfl

end Localized

lemma chain_dot {p : V 4} {f : V 4 → ℝ} {g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p)) (v : V 4) :
    grad (g ∘ f) p ⬝ᵥ v = (grad f p ⬝ᵥ v) * deriv g (f p) := by
  rw [grad_dot, grad_dot, fderiv_comp _ hg hf, ContinuousLinearMap.comp_apply]
  rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

open Real.smoothTransition

lemma cd_st {x : ℝ} : ContDiffAt ℝ 1 smoothTransition x :=
  Real.smoothTransition.contDiffAt (n := 1)

/-! ### Integrating the volume weight

For bounding the integral of 1/Q, instead of polar coordinates we use
another divergence calculation.
-/

section

def ψ (x : ℝ) := smoothTransition (x - 1) * Real.log x

def R (p : V 4) := ψ (Q p) • radial p

private lemma vanish_R {p : V 4} (hq : Q p < 1) : R p = 0 := by
  simp [R, ψ, zero_of_nonpos (sub_nonpos.mpr hq.le)]

private lemma ev_R {p : V 4} (ht : 0 < t p) (hq : Q p < 1) :
    ∀ᶠ q in 𝓝 p, R q = 0 :=
  ((cont_Q ht).eventually (gt_mem_nhds hq)).mono fun _ h => vanish_R h

private lemma cd_ψ {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 ψ x :=
  (cd_st.comp _ (contDiffAt_id.sub contDiffAt_const)).mul (contDiffAt_id.log hx.ne')

private lemma loc_R {a : ℝ} (ha : 0 < a) : Localized R a := by
  refine ⟨ha, fun x => ?_, fun _ => vanish_R⟩
  have ht : 0 < t (tx a x) := by simpa
  rcases lt_or_ge (Q (tx a x)) 1 with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (ev_R ht h)
  have hp := Inside.of_Q ht (zero_lt_one.trans_le h)
  exact ((cd_ψ hp.Q_pos).comp _ hp.cd_Q).smul (cd_radial hp)

private lemma slope_ψ {x : ℝ} (hx : 1 ≤ x) :
    smoothTransition (x-1) * x⁻¹ ≤ deriv ψ x := by
  have := (((cd_st.differentiableAt one_ne_zero).hasDerivAt.comp x
    ((hasDerivAt_id' x).sub_const 1)).mul
    (Real.hasDerivAt_log (zero_lt_one.trans_le hx).ne')).deriv
  change deriv ψ x = _ at this
  rw [this, mul_one]
  exact le_add_of_nonneg_left (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
    (Real.log_nonneg hx))

private lemma div_R {p : V 4} (hp : Inside p) :
    divg R p = 2 * (1 - θ p) * deriv ψ (Q p) + ψ (Q p) * (-3 / t p) := by
  have hd := (hp.cd_Q (m := 1)).differentiableAt one_ne_zero
  have he := (cd_ψ hp.Q_pos).differentiableAt one_ne_zero
  have := divg_smul (he.comp _ hd) ((cd_radial hp).differentiableAt one_ne_zero)
  rw [chain_dot hd he, dot_radial hp, divg_radial hp] at this
  exact this

private lemma div_R_lower {p : V 4} (ht : 1 ≤ t p) :
    smoothTransition (Q p - 1) / Q p ≤
      divg R p + (2 + 3 * Real.log (t p)) / t p := by
  have ht' := zero_lt_one.trans_le ht
  have hl := Real.log_nonneg ht
  rcases lt_or_ge (Q p) 1 with h|h
  · rw [divg_vanish (ev_R ht' h), zero_of_nonpos (sub_nonpos.mpr h.le), zero_div, zero_add]
    positivity
  have hq := zero_lt_one.trans_le h
  have hp := Inside.of_Q ht' hq
  let s := smoothTransition (Q p - 1)
  have hs : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs' : s ≤ 1 := Real.smoothTransition.le_one _
  have hψ : ψ (Q p) ≤ Real.log (t p) :=
    (mul_le_of_le_one_left (Real.log_nonneg h) hs').trans (Real.log_le_log hq hp.Q_le)
  rw [div_R hp]
  calc
    s / Q p ≤ 2 * s / Q p := by gcongr; linarith
    _ = 2 * (1-θ p) * (s * (Q p)⁻¹) + ψ (Q p) * (-3 / t p) +
        (2 * s + 3 * ψ (Q p)) / t p := by
          field_simp
          linear_combination 2*s * t_mul_θ p
    _ ≤ _ := by
      have := sub_nonneg.mpr (θ_le p)
      have : 2 * s ≤ 2 := by linarith
      gcongr
      exact slope_ψ h

def cube (a : ℝ) : Set (V 3) := Metric.closedBall 0 a
def logarithmic (a : ℝ) := 2 + 3 * Real.log a
def box (a : ℝ) := (cube a).indicator (fun _ => logarithmic a / a)

/-- Envelope for `volWt`, having explicit integral. -/
def envelope (p : V 4) := (divg R p + box (t p) (sp p)) / t p ^ 3

lemma envelope_lower {p : V 4} (ht : 1 ≤ t p) :
    smoothTransition (Q p - 1) / Q p / t p ^ 3 ≤ envelope p := by
  unfold envelope box
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hx : sp p ∈ cube (t p)
  · rw [indicator_of_mem hx]; exact div_R_lower ht
  rw [indicator_of_notMem hx]
  simp [cube] at hx
  have htp := zero_lt_one.trans_le ht
  have h : Q p < 1 := by simpa [t] using outside_Q htp hx.le
  rw [divg_vanish (ev_R htp h), zero_of_nonpos (sub_nonpos.mpr h.le), zero_div, zero_add]

lemma envelope_vol {p : V 4} (ht : 1 ≤ t p) (hq : 2 ≤ Q p) : volWt p ≤ envelope p := by
  have h := envelope_lower ht
  rw [one_of_one_le (by linarith), div_div, mul_comm, one_div] at h
  exact h

lemma envelope_nonneg {p : V 4} (ht : 1 ≤ t p) : 0 ≤ envelope p := by
  refine le_trans ?_ (envelope_lower ht)
  rcases lt_or_ge (Q p) 1 with h|h
  · rw [zero_of_nonpos (sub_nonpos.mpr h.le), zero_div, zero_div]
  have := Real.smoothTransition.nonneg (Q p - 1)
  positivity

lemma int_box (a : ℝ) : Integrable (box a) :=
  (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
    measurableSet_closedBall

lemma int_envelope {a : ℝ} (ha : 0 < a) : Integrable (fun x => envelope (tx a x)) := by
  simp only [envelope, sp_tx, t_tx]
  exact ((loc_R ha).int_div.add (int_box a)).div_const _

lemma integral_envelope {a : ℝ} (ha : 0 < a) :
    ∫ x, envelope (tx a x) = 8 * logarithmic a / a := by
  have hr := (loc_R ha).balance.deriv
  have he : flux R = fun _ => 0 := by ext; simp [flux, R, radial_time]
  rw [he, deriv_const] at hr
  simp only [envelope, sp_tx, t_tx]
  rw [integral_div, integral_add (loc_R ha).int_div (int_box a), ← hr, zero_add]
  unfold box cube
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real,
    Real.volume_pi_closedBall _ ha.le, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  field_simp
  ring

end

/-! ### Integral bounds -/

lemma set_integral_bound {f g : Hy (V 3 → ℝ)} {S : Hy (Set (V 3))}
    (hs : Ev (MeasurableSet S))
    (hf : Ev (IntegrableOn f S)) (hg : Ev (IntegrableOn g S))
    (hpos : Ev (∀ x ∈ S, 0 ≤ g x))
    (h : ∀ x : Hy (V 3), Ev (x ∈ S) → max 0 (f x) ≲ g x) :
    max 0 (∫ x in S, f x) ≲ ∫ x in S, g x := by
  obtain ⟨C,hc,hc',hb⟩ := Budget.base.uniform (· ∈ S) (fun x => max 0 (f x)) g
    (fun x hx => Budget.base.of_bound (h x hx))
  change C ≲ 1 at hc
  apply Bound.trans (y := C * ∫ x in S, g x) _ (by ugrow [hc])
  apply Bound.of_le (.of_forall (le_max_left _ _))
  filter_upwards [hs,hf,hg,hpos,hc',hb] with _ hs hf hg hpos hc' hb
  apply max_le
  · exact mul_nonneg hc'.le (setIntegral_nonneg hs hpos)
  rw [← integral_const_mul]
  apply setIntegral_mono_on hf (hg.const_mul C) hs
  intro x hx
  specialize hb x hx
  rw [abs_of_nonneg (le_max_left ..), abs_of_nonneg (hpos x hx)] at hb
  exact (le_max_right ..).trans hb

lemma integral_cost {f : Hy (V 3 → ℝ)} {a b : Hy ℝ} (ha : Ev (1 ≤ a)) (hb : Ev (0 ≤ b))
    (hf : Ev (Integrable f)) (h : ∀ x : Hy (V 3), max 0 (f x) ≲ b * envelope (tx a x)) :
    max 0 (∫ x, f x) ≲ b * logarithmic a / a := by
  have ha' := ha.mono fun ha => zero_lt_one.trans_le ha
  have h' := set_integral_bound (S := univ) (.of_forall .univ)
    (by simpa) (ha'.mono fun hp => ((int_envelope hp).const_mul b).integrableOn)
    ((ha.and hb).mono fun hz x _ => mul_nonneg hz.2 (envelope_nonneg (by simpa using hz.1)))
    (fun x _ => h x)
  simp only [setIntegral_univ, integral_const_mul] at h'
  ugrow [h',ha'.mono fun ha => integral_envelope ha]

/-! ### Current with cutoffs -/

def χ (x : ℝ) := smoothTransition (2*x - 5)
def ζ (δ x : ℝ) := smoothTransition (x / δ)

lemma cd_χ {x : ℝ} : ContDiffAt ℝ 1 χ x :=
  cd_st.comp _ ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)

lemma cd_ζ (δ : ℝ) {x : ℝ} : ContDiffAt ℝ 1 (ζ δ) x :=
  cd_st.comp _ (contDiffAt_id.div_const _)

lemma mono_ζ {δ : ℝ} (hδ : 0 < δ) : Monotone (ζ δ) :=
  fun _ _ h => Real.smoothTransition.monotone (by gcongr)

lemma χ_one {x : ℝ} (hx : 3 ≤ x) : χ x = 1 := one_of_one_le (by linarith)

lemma χ_flat {x : ℝ} (hx : 3 < x) : deriv χ x = 0 := by
  have he : χ =ᶠ[𝓝 x] fun _ => 1 := (lt_mem_nhds hx).mono fun _ h => χ_one h.le
  rw [he.deriv_eq, deriv_const]

lemma ζ_one {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : ζ δ x = 1 :=
  one_of_one_le ((one_le_div hδ).mpr hx)

lemma ζ_flat {δ x : ℝ} (hδ : 0 < δ) (hx : δ < x) : deriv (ζ δ) x = 0 := by
  have he : ζ δ =ᶠ[𝓝 x] fun _ => 1 := (lt_mem_nhds hx).mono fun _ h => ζ_one hδ h.le
  rw [he.deriv_eq, deriv_const]

section

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {m : Mode} {N : ℕ}

def cut (m : Mode) (s : System ι ρ) (N : ℕ) (δ : ℝ) (p : V 4) :=
  χ (Q p) • ζ δ (s.slab.φ p) • K m s N p

def damp (z : ℝ) (F : V 4 → V 4) (p : V 4) := divg F p + z / t p * F p 0

section
variable {s : System ι ρ} {δ : ℝ} {p : V 4}

lemma cut_eq (hq : 3 ≤ Q p) (hδ : 0 < δ) (hw : δ ≤ s.slab.φ p) :
    cut m s N δ p = K m s N p := by
  rw [cut, χ_one hq, ζ_one hδ hw, one_smul, one_smul]

lemma cut_low (hq : Q p < 5/2) : cut m s N δ p = 0 := by
  rw [cut, χ, zero_of_nonpos (by linarith), zero_smul]

lemma cut_out (hδ : 0 < δ) (hw : s.slab.φ p < 0) : cut m s N δ p = 0 := by
  rw [cut, ζ, zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw.le hδ.le), zero_smul, smul_zero]

lemma cut_slice (hs : 0 ≤ K m s N p 0) :
    cut m s N δ p 0 ∈ Icc 0 (K m s N p 0) := by
  simp only [cut, χ, ζ, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  exact ⟨mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) hs, mul_le_of_le_one_left hs
    ((mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _))⟩

lemma cd_cut (hp : Inside p) (hφ : ContDiffAt ℝ 1 s.slab.φ p)
    (hk : ContDiffAt ℝ 1 (K m s N) p) :
    ContDiffAt ℝ 1 (cut m s N δ) p :=
  (cd_χ.comp _ hp.cd_Q).smul (((cd_ζ _).comp _ hφ).smul hk)

lemma damp_smul {w : V 4 → ℝ} {g : ℝ → ℝ} {F : V 4 → V 4}
    (hw : DifferentiableAt ℝ w p) (hg : DifferentiableAt ℝ g (w p))
    (hF : DifferentiableAt ℝ F p) (z : ℝ) :
    damp z (fun q => (g ∘ w) q • F q) p =
      (grad w p ⬝ᵥ F p) * deriv g (w p) + g (w p) * damp z F p := by
  rw [damp, divg_smul (hg.comp _ hw) hF, chain_dot hw hg, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, damp]
  ring

private lemma clip {x d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b) :
    smoothTransition x * d ≤ b :=
  (mul_le_mul_of_nonneg_left hd (nonneg _)).trans (mul_le_of_le_one_left hb (le_one _))

lemma damp_cut (hp : Inside p) (hφ : ContDiffAt ℝ 1 s.slab.φ p)
    (hk : ContDiffAt ℝ 1 (K m s N) p)
    (hδ : δ ∈ Ioc 0 1)
    (hw : s.slab.φ p ≤ 1 → grad s.slab.φ p ⬝ᵥ K m s N p ≤ 0) (z : ℝ) :
    max 0 (damp z (cut m s N δ) p) ≤
      |(grad Q p ⬝ᵥ K m s N p) * deriv χ (Q p)| + max 0 (damp z (K m s N) p) := by
  have hf := hφ.differentiableAt one_ne_zero
  have hg := (cd_ζ δ (x := s.slab.φ p)).differentiableAt one_ne_zero
  have hd := hk.differentiableAt one_ne_zero
  apply max_le (add_nonneg (abs_nonneg _) (le_max_left ..))
  refine (damp_smul (F := fun q => (ζ δ ∘ s.slab.φ) q • K m s N q)
    ((hp.cd_Q (m := 1)).differentiableAt one_ne_zero)
    (cd_χ.differentiableAt one_ne_zero) ((hg.comp _ hf).smul hd) z).le.trans ?_
  apply add_le_add
  · rw [dotProduct_smul, smul_eq_mul, mul_assoc]
    exact clip (abs_nonneg _) (le_abs_self _)
  · rw [damp_smul hf hg hd]
    refine clip (le_max_left ..) ((add_le_of_nonpos_left ?_).trans
      (clip (le_max_left ..) (le_max_right ..)))
    rcases le_or_gt (s.slab.φ p) 1 with he|he
    · exact mul_nonpos_of_nonpos_of_nonneg (hw he) (mono_ζ hδ.1).deriv_nonneg
    · rw [ζ_flat hδ.1 (hδ.2.trans_lt he), mul_zero]

end

lemma region_Q {p : V 4} {a b : ℝ} (ht : 0 < t p) (ht' : t p ∈ Icc a b) (hq : 2 ≤ Q p) :
    region a b p := by
  have hi := Inside.of_Q ht (show 0 < Q p by linarith)
  exact ⟨ht',by linarith [hi.Q_le_twice]⟩

lemma interior_Q {p : V 4} (ht : 8 ≤ t p) (he : ¬ nearEdge p) : 7/2 ≤ Q p := by
  have ht' : 0 < t p := by linarith
  refine le_of_mul_le_mul_left ?_ ht'
  rw [t_mul_Q ht'.ne']
  unfold nearEdge at he
  have hr := rad_nonneg (sp p)
  nlinarith

variable {s : Hy (System ι ρ)} {p : Hy (V 4)} {a δ : Hy ℝ}

lemma Active.edge_err (h : Active m s N p) (ht : Ev (8 ≤ t p)) :
    (grad Q p ⬝ᵥ K m s N p) * deriv χ (Q p) ≲ (s.rate p)^3 * volWt p := by
  rcases ev_or.mp (.of_forall (lt_or_ge 3 (Q p))) with hq|hq
  · ugrow [hq.mono fun h' => χ_flat h']
  have he : Ev (nearEdge p) := (ht.and hq).mono fun g => by
    by_contra he
    linarith [interior_Q g.1 he, g.2]
  have hb : Q p ≲ 1 := by ugrow [h.site.good.Q_pos,hq]
  have hc : Continuous (deriv χ) :=
    (contDiff_iff_contDiffAt.mpr (fun _ => cd_χ)).continuous_deriv le_rfl
  have hd : deriv χ (Q p) ≲ 1 := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := (3 : ℝ))).exists_bound_of_continuousOn
      hc.continuousOn
    have := (h.site.good.Q_pos.and hq).mono fun g => hC (Q p) ⟨g.1.le, g.2⟩
    ugrow [this]
  ugrow [hb,hd,h.edge he,h.site.small]

structure CutAt (m : Mode) (s : Hy (System ι ρ)) (N : ℕ) (δ : Hy ℝ)
    (p : Hy (V 4)) : Prop where
  reg : Ev (ContDiffAt ℝ 1 (cut m s N δ) p)
  slice : Ev (0 ≤ cut m s N δ p 0)
  initial : Ev (t p = s.slab.a) →
    max 0 (cut m s N δ p 0) ≲ (s.rate p)^6 * t p * envelope p
  source : max 0 (damp (s.rate p) (cut m s N δ) p) ≲ (s.rate p)^3 * envelope p

lemma Active.cutAt (h : Active m s N p) (ht : Ev (8 ≤ t p))
    (hq : Ev (2 ≤ Q p)) (hδ : Ev (δ ∈ Ioc 0 1)) : CutAt m s N δ p := by
  have hp := h.site.good.ev
  have hf := (h.valid.sector.smooth.and h.here).mono fun g => g.1 p g.2.1
  have hc := h.slice.mono fun hs => cut_slice (δ := δ) hs
  have hv : volWt p ≲ envelope p :=
    .of_le (h.site.vol.mono fun h => h.le) ((ht.and hq).mono fun g =>
      envelope_vol (le_trans (by norm_num) g.1) g.2)
  refine ⟨?_,hc.mono (fun g => g.1),fun he => ?_,?_⟩
  · filter_upwards [hp,hf,h.smooth] with _ hp hf hk using cd_cut hp hf hk
  · refine Bound.trans (.of_le (.of_forall (le_max_left ..)) (hc.mono fun g =>
      max_le (g.1.trans g.2) g.2)) ?_
    ugrow [hv,h.initial he]
  · have hw := ev_imp.mpr h.wall
    refine Bound.trans (.of_le (.of_forall (le_max_left ..))
      ((((hp.and hf).and h.smooth).and (hδ.and hw)).mono fun g =>
        damp_cut g.1.1.1 g.1.1.2 g.1.2 g.2.1 g.2.2 (s.rate p))) ?_
    unfold damp
    ugrow [hv,h.edge_err ht,h.divergence]

lemma cutAt_zero (h : Ev (∀ᶠ q in 𝓝 p, cut m s N δ q = 0)) : CutAt m s N δ p := by
  have hz := h.mono fun g => congrFun g.self_of_nhds 0
  simp only [Pi.zero_apply] at hz
  refine ⟨h.mono (fun g => contDiffAt_const.congr_of_eventuallyEq g),
    hz.mono (fun g => g.ge), fun _ => ?_, ?_⟩
  · exact Bound.trans (.of_le (.of_forall (le_max_left ..))
      (hz.mono fun g => max_le le_rfl g.le)) .zero
  · exact Bound.trans (.of_le (.of_forall (le_max_left ..))
      ((h.and hz).mono fun g => max_le le_rfl
        (by rw [damp, divg_vanish g.1, g.2, mul_zero, add_zero]))) .zero

/-! ### Integrating under the response hypothesis -/

structure Live (m : Mode) (s : Hy (System ι ρ)) (N : ℕ) (a : Hy ℝ) : Prop where
  valid : Valid s N m
  mem : Ev (a ∈ Icc s.slab.a s.slab.b)
  active {p : Hy (V 4)} : Ev (t p = a) → Ev (s.slab.here p) → Active m s N p

def energy (m : Mode) (s : System ι ρ) (N : ℕ) (δ : ℝ) :=
  flux (cut m s N δ)

namespace Live

variable (h : Live m s N a)
include h

omit [Fintype ι] [Fintype ρ] in
lemma late (c : ℝ) : Ev (c ≤ a) :=
  ((h.valid.late.eventually (eventually_ge_atTop c)).and h.mem).mono fun _ g =>
    g.1.trans g.2.1

variable (hδ : Ev (δ ∈ Ioc 0 1))
include hδ

lemma cutAt' (ht : Ev (t p = a)) : CutAt m s N δ p := by
  have ht' := (ht.and (h.late 8)).mono fun g => g.2.trans g.1.ge
  have ht0 := ht'.mono fun g => lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) g
  rcases ev_or.mp (.of_forall (lt_or_ge (Q p) (5/2))) with hq|hq
  · apply cutAt_zero
    exact (ht0.and hq).mono fun g => ((cont_Q g.1).eventually (gt_mem_nhds g.2)).mono
      fun _ h => cut_low h
  have hq' := hq.mono fun h => le_trans (by norm_num : (2:ℝ) ≤ 5/2) h
  have hr : Ev (region s.slab.a s.slab.b p) := by
    filter_upwards [ht0,ht,h.mem,hq'] with _ h0 he hm hq
    exact region_Q h0 (he.symm ▸ hm) hq
  rcases ev_or.mp (.of_forall (le_or_gt 0 (s.slab.φ p))) with hw|hw
  · exact (h.active ht (hr.and hw)).cutAt ht' hq' hδ
  · apply cutAt_zero
    filter_upwards [h.valid.sector.smooth,hr,hδ,hw] with _ hf hr hδ hw
    exact ((hf p hr).continuousAt.eventually (gt_mem_nhds hw)).mono fun _ hg =>
      cut_out hδ.1 hg

lemma cutAt (x : Hy (V 3)) : CutAt m s N δ (tx a x) :=
  h.cutAt' hδ (.of_forall (t_tx ..))

lemma localized : Ev (Localized (cut m s N δ) a) :=
  ((ev_forall.mpr fun x => (h.cutAt hδ x).reg).and (h.late 1)).mono fun g =>
    ⟨zero_lt_one.trans_le g.2, g.1, fun _ h => cut_low (h.trans (by norm_num))⟩

lemma slice : Ev (∀ x, 0 ≤ cut m s N δ (tx a x) 0) :=
  ev_forall.mpr fun x => (h.cutAt hδ x).slice

lemma nonneg : Ev (0 ≤ energy m s N δ a) :=
  (h.slice hδ).mono fun g => integral_nonneg g

lemma diff : Ev (DifferentiableAt ℝ (energy m s N δ) a) :=
  (h.localized hδ).mono fun g => g.balance.differentiableAt

omit [Fintype ι] [Fintype ρ] hδ in
lemma small : Ev (0 < a) ∧ Ev (0 < s.σ a) ∧ s.σ a ≺ 1 ∧ s.σ a * logarithmic a ≲ 1 := by
  refine ⟨(h.late 1).mono (fun g => zero_lt_one.trans_le g),
    (h.valid.weights.and h.mem).mono (fun g => (g.1 a g.2).1),
    (h.valid.small h.mem).1, ?_⟩
  unfold logarithmic
  ugrow [h.valid.small h.mem]

lemma initial (he : Ev (a = s.slab.a)) : energy m s N δ a ≺ 1 := by
  have hb := integral_cost (b := (s.σ a)^6 * a) (h.late 1)
    (by ugrow [h.small]) ((h.localized hδ).mono fun g => g.integrable 0)
    (fun x => by simpa [System.rate] using (h.cutAt hδ x).initial (by simpa))
  have hn := (h.nonneg hδ).mono fun g => max_eq_right g
  unfold energy flux at *
  ugrow [hb,hn,h.small]

lemma slope :
    max 0 (deriv (energy m s N δ) a + s.σ a / a * energy m s N δ a) ≺ s.σ a / a := by
  have hb := integral_cost (b := (s.σ a)^3) (h.late 1)
    (by ugrow [h.small])
    ((h.localized hδ).mono fun g => g.int_div.add ((g.integrable 0).const_mul (s.σ a / a)))
    (fun x => by simpa [damp, System.rate] using (h.cutAt hδ x).source)
  simp only [Pi.add_apply] at hb
  refine (hb.congr ?_ (.of_forall rfl)).trans_strict (by ugrow [h.small])
  filter_upwards [h.localized hδ] with _ g
  rw [integral_add g.int_div ((g.integrable 0).const_mul _), integral_const_mul, ← g.balance.deriv]
  rfl

lemma at_peak (hd : Ev (0 ≤ deriv (energy m s N δ) a)) :
    energy m s N δ a ≺ 1 := by
  have hg := Ev.of_forall (le_max_right 0 (deriv (energy m s N δ) a +
    s.σ a / a * energy m s N δ a))
  ugrow [hg,hd,h.small,h.slope hδ,h.nonneg hδ]

end Live

private lemma peak {f : ℝ → ℝ} {u v : ℝ} (hu : u ≤ v)
    (hf : ∀ x ∈ Icc u v, DifferentiableAt ℝ f x) :
    ∃ x ∈ Icc u v, f v ≤ f x ∧ (x = u ∨ 0 ≤ deriv f x) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  refine ⟨x,hx,hm (right_mem_Icc.mpr hu),?_⟩
  rcases hx.1.eq_or_lt with he|hlt
  · exact .inl he.symm
  right
  apply ge_of_tendsto ((hf x hx).hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [Ico_mem_nhdsLT hlt] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ⟨hy.1,hy.2.le.trans hx.2⟩))
    (sub_nonpos.mpr hy.2.le)

/-- Active through time a. -/
structure Through (m : Mode) (s : Hy (System ι ρ)) (N : ℕ) (a : Hy ℝ) : Prop where
  valid : Valid s N m
  mem : Ev (a ∈ Icc s.slab.a s.slab.b)
  active {p : Hy (V 4)} : Ev (s.slab.here p) → Ev (t p ≤ a) → Active m s N p

namespace Through

variable (h : Through m s N a)
include h

omit [Fintype ι] [Fintype ρ] in
lemma mono {x : Hy ℝ} (hx : Ev (x ∈ Icc s.slab.a a)) : Through m s N x :=
  ⟨h.valid,(hx.and h.mem).mono (fun g => ⟨g.1.1,g.1.2.trans g.2.2⟩), fun hp ht =>
    h.active hp ((ht.and hx).mono fun g => g.1.trans g.2.2)⟩

omit [Fintype ι] [Fintype ρ] in
lemma live : Live m s N a :=
  ⟨h.valid,h.mem,fun ht hp => h.active hp (ht.mono fun e => e.le)⟩

/-- Small slice energy, with no lower bound needed for the sector cutoff width. -/
lemma energy_small (hδ : Ev (δ ∈ Ioc 0 1)) : energy m s N δ a ≺ 1 := by
  have hd : Ev (∀ x ∈ Icc s.slab.a a, DifferentiableAt ℝ (energy m s N δ) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h.mono (x := x) hx).live.diff hδ
  obtain ⟨x,hx⟩ := ev_exists.mp ((h.mem.and hd).mono fun g => peak g.1.1 g.2)
  refine Bound.trans_strict (.of_le (h.live.nonneg hδ) (hx.mono fun g => g.2.1)) ?_
  have hl := (h.mono (hx.mono fun g => g.1)).live
  rcases ev_or.mp (hx.mono fun g => g.2.2) with he|he
  · exact hl.initial hδ he
  · exact hl.at_peak hδ he

end Through

/-! ## Pointwise estimate

### Spatial conormal chart -/

/-- Spatial chart, valued in spacetime at the same time. -/
def patch (p : V 4) (z : V 3) := chart p (tx 0 z)

def baseD (p : V 4) (z : V 3) := den p (tx 0 z)

@[simp] lemma time_patch (p : V 4) (z : V 3) : t (patch p z) = t p := by
  simp [patch,t_chart]

section

variable {p : V 4} (hp : Inside p)
include hp

lemma baseD_pos (z : V 3) : 0 < baseD p z := hp.den_pos _

lemma patch_inside (z : V 3) : Inside (patch p z) := hp.chart_inside (by simp)

lemma patch_zero : patch p 0 = p := by simp [patch, hp.chart_zero]

lemma Q_patch (z : V 3) : Q (patch p z) = Q p / baseD p z ^ 2 := by
  simpa [patch,baseD] using hp.Q_chart (z := tx 0 z) (by simp)

lemma diff_patch (z : V 3) : DifferentiableAt ℝ (patch p) z :=
  hp.diff_chart.comp z ((differentiableAt_const _).tx differentiableAt_id)

lemma jac_patch (z : V 3) :
    jacmat (fun y => sp (patch p y)) z =
      (t (patch p z) / baseD p z) • (1 - vecMulVec (n (patch p z)) (n (patch p z))) := by
  ext i j
  have he := hp.boost_chart (z := tx 0 z) (by simp) j
  rw [field_succ, field_zero, ← pd_tx_right hp.diff_chart j] at he
  have h := congrArg (fun v => sp v i) he
  simp only [sp_tx, Pi.single_apply, sp_add, sp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  change (if i = j then t (patch p z) else 0) =
      n (patch p z) j * sp (patch p z) i +
        baseD p z * sp (pd j (patch p) z) i at h
  rw [← mul_n (patch_inside hp z).t_pos.ne'] at h
  rw [jacmat_apply, pd_sp_comp (diff_patch hp z), Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply]
  field_simp [(baseD_pos hp z).ne']
  split_ifs at * <;> linear_combination -h

lemma rad_der (z : V 3) :
    fderiv ℝ (patch p) z (n (patch p z)) =
      (Q (patch p z) / baseD p z) • tx 0 (n (patch p z)) := by
  apply t_sp_ext
  · rw [← fderiv_t (patch p z), ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp _ diff_t (diff_patch hp z)]
    rw [show t ∘ patch p = fun _ => t p from funext (time_patch p)]
    simp [t]
  · rw [← fderiv_sp (patch p z), ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp _ (differentiable_sp _) (diff_patch hp z), ← jacmat_mulVec]
    simp only [Function.comp_def, jac_patch hp, sp_smul, sp_tx]
    rw [smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      ← t_mul_θ, θ]
    module

omit hp in
lemma det_rank (v : V 3) : (1 - vecMulVec v v).det = 1 - (v ⬝ᵥ v) := by
  have : replicateCol Unit (-v) * replicateRow Unit v = -vecMulVec v v := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
  rw [sub_eq_add_neg, ← this, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_neg, ← sub_eq_add_neg]

def pathSpace (p : V 4) (r : ℝ) (v : V 3) := sp (patch p (r • v))

lemma path_diff (r : ℝ) (v : V 3) : DifferentiableAt ℝ (pathSpace p r) v :=
  (diff_patch hp _).sp.comp v (differentiableAt_id.const_smul r)

lemma path_inj {r : ℝ} (hr : r ≠ 0) : Function.Injective (pathSpace p r) := by
  intro v w he
  have he' : patch p (r • v) = patch p (r • w) := t_sp_ext (by simp) he
  have := congrArg (coord p) he'
  rw [patch, patch, hp.coord_chart (by simp), hp.coord_chart (by simp)] at this
  exact smul_right_injective _ hr (by simpa using congrArg sp this)

omit hp in
lemma det_eq (g : V 3 → V 3) (v : V 3) :
    (fderiv ℝ g v).det = (jacmat g v).det := by
  change LinearMap.det (fderiv ℝ g v).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  rfl

lemma jac_path (r : ℝ) (v : V 3) :
    jacmat (pathSpace p r) v =
      r • jacmat (fun y => sp (patch p y)) (r • v) := by
  ext i j
  rw [jacmat_apply, Matrix.smul_apply, jacmat_apply]
  have he := pd_comp (i := j) (x := v) (f := r • id)
    (diff_patch hp _).sp (differentiableAt_id.const_smul r)
  rw [pd_const_smul, pd_id, map_smul] at he
  exact congrFun he i

def vol (p : V 4) := t p ^ 2 * Q p

lemma det_path (r : ℝ) (v : V 3) :
    (fderiv ℝ (pathSpace p r) v).det =
      r^3 * (vol (patch p (r • v)) / baseD p (r • v)^3) := by
  rw [det_eq, jac_path hp, jac_patch hp, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
    det_rank, vol, ← t_mul_θ, θ, div_pow]
  ring

lemma vol_pos : 0 < vol p := mul_pos (pow_pos hp.t_pos _) hp.Q_pos

end

/-! ### A cone of paths staying in the sector -/

lemma near_small {x : Hy ℝ} (hx : Near (𝓝 0) x) : x ≺ 1 := by
  apply little_one_iff.mp
  intro C hC
  simpa using hx.mem (Metric.closedBall_mem_nhds (0:ℝ) hC)

variable {n₀ : V 3} {z v : Hy (V 3)}

lemma near_baseD (hn : Near (𝓝 n₀) (n p)) (hz : Near (𝓝 0) z) :
    Near (𝓝 1) (baseD p z) := by
  let f := fun y : V 3 × V 3 =>
    √(1 - (y.1 ⬝ᵥ y.1) + ((y.1 + y.2) ⬝ᵥ (y.1 + y.2)))
  have hf : Continuous f := by unfold f dotProduct; fun_prop
  simpa [baseD,den,θ,f] using (hn.prodMk hz).map_nhds hf.continuousAt

lemma near_n (hp : Good p) (hn : Near (𝓝 n₀) (n p)) (hz : Near (𝓝 0) z) :
    Near (𝓝 n₀) (n (patch p z)) := by
  have h := ((near_baseD hn hz).inv one_ne_zero).smul (hn.add hz)
  simp only [inv_one,add_zero,one_smul] at h
  refine h.congr (hp.ev.mono fun g => ?_)
  rw [patch, g.n_chart (by simp), sp_tx]; rfl

def wallDerivative (s : Slab) (p : V 4) (z v : V 3) :=
  fderiv ℝ (s.φ ∘ patch p) z v

section
variable {s : Slab} {p : V 4} {z : V 3} (hp : Inside p)
  (hf : DifferentiableAt ℝ s.φ (patch p z))
include hp hf

lemma wallDerivative_n :
    wallDerivative s p z (n (patch p z)) =
      (Q (patch p z) * (grad s.φ (patch p z) ⬝ᵥ tx 0 (n (patch p z)))) / baseD p z := by
  rw [wallDerivative, fderiv_comp _ hf (diff_patch hp z), ContinuousLinearMap.comp_apply,
    rad_der hp, map_smul, smul_eq_mul, grad_dot, div_mul_eq_mul_div]

lemma pd_wallDerivative (i : Fin 3) :
    pd i (s.φ ∘ patch p) z =
      (baseD p z)⁻¹ *
        (Z i.succ s.φ (patch p z) - n (patch p z) i * Z 0 s.φ (patch p z)) :=
  (pd_tx_right (f := s.φ ∘ chart p) (t := 0) (x := z)
    (hf.comp (tx 0 z) (f := chart p) hp.diff_chart) i).trans
    (hp.pd_succ_chart (by simp) hf i)

end

def stableD (p : V 4) (z : V 3) := baseD p z ∈ Icc (1/2) (21/20)

lemma stableD_est (hd : Ev (stableD p z)) : Ev (0 < baseD p z) ∧ baseD p z ≐ 1 := by
  ugrow [hd.mono (fun h => h.1), hd.mono (fun h => h.2)]

lemma positive_der {s : Hy Slab} (hs : Sector s) (hp : Good p)
    (hd : Ev (stableD p z)) (hv : ‖v - n (patch p z)‖ ≺ 1)
    (hq : Ev (s.here (patch p z))) (hw : Ev (s.φ (patch p z) ≤ 1)) :
    Ev (0 < wallDerivative s p z v) := by
  have hf := (hs.smooth.and hq).mono fun g => (g.1 _ g.2.1).differentiableAt one_ne_zero
  have hg : Good (patch p z) := hq.mono fun h => h.1.inside
  have hb : ‖grad (s.φ ∘ patch p) z‖ ≲ 1 := by
    apply b_pi
    intro i
    have he := (hp.ev.and hf).mono fun g => pd_wallDerivative g.1 g.2 i
    change pd i _ _ ≲ 1
    ugrow [he, hs.upper hq hw 0, hs.upper hq hw i.succ,
      (b_apply _ i).trans hg.n_bound, stableD_est hd]
  have hl : wallDerivative s p z v - wallDerivative s p z (n (patch p z)) ≺ 1 := by
    have he : Ev (wallDerivative s p z v - wallDerivative s p z (n (patch p z)) =
        (v - n (patch p z)) ⬝ᵥ grad (s.φ ∘ patch p) z) := by
      refine .of_forall ?_
      intro
      unfold wallDerivative
      rw [← map_sub, fderiv_apply_eq_sum_pd]
      rfl
    ugrow [he,b_dot (v - n (patch p z)) (grad (s.φ ∘ patch p) z),hb,hv]
  obtain ⟨c,hc,he⟩ := hs.lower
  have he' := ((he.and hq).and hw).mono fun g => g.1.1 _ g.1.2 g.2
  have hn := (hp.ev.and hf).mono fun g => wallDerivative_n g.1 g.2
  ugrow [hc,he',hn,stableD_est hd,hl]

lemma right_rise {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hd)] with y hy hp
  rw [slope_def_field] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp hp)

lemma maintain {f g : ℝ → ℝ} {c d : ℝ} (hf : ∀ x ∈ Icc 0 c, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc 0 c, f x = d → 0 < g x) (h : d ≤ f 0) :
    Icc 0 c ⊆ f ⁻¹' Ici d := by
  have hc : ContinuousOn f (Icc 0 c) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h ?_
  · rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  rintro x ⟨hd,hx⟩
  have hx' := Ico_subset_Icc_self hx
  change d ≤ f x at hd
  rcases hd.eq_or_lt with he|hl
  · exact (right_rise (hf x hx') (hg x hx' he.symm)).mono fun _ h => he.le.trans h.le
  · exact (hf x hx').continuousAt.continuousWithinAt.eventually (le_mem_nhds hl)

def path (p : V 4) (r : ℝ) (v : V 3) := patch p (r • v)

@[simp] lemma t_path (p : V 4) (r : ℝ) (v : V 3) : t (path p r v) = t p := time_patch ..

def forward (s : Slab) (p : V 4) (r : ℝ) (v : V 3) :=
  stableD p (r • v) ∧ (s.here (path p r v) → s.φ (path p r v) ≤ 1 →
    0 < wallDerivative s p (r • v) v)

lemma cone {s : Hy Slab} (hs : Sector s) (hp : Good p) :
    ∃ o : V 3, ∃ c : ℝ, 0 < c ∧ Ev (∀ v ∈ Metric.closedBall o c,
      ∀ r ∈ Icc 0 c, forward s p r v) := by
  obtain ⟨o,ho⟩ := exists_near_of_norm_le (x := n p) (hp.ev.mono fun g => g.norm_n.le)
  have hn : ∀ y : Hy (ℝ × V 3), Near (𝓝 (0,o)) y → Ev (forward s p y.1 y.2) := by
    intro y hy
    have hz : Near (𝓝 0) (y.1 • y.2) := by simpa using hy.fst.smul hy.snd
    have hd : Ev (stableD p (y.1 • y.2)) :=
      (near_baseD ho hz).mem (Icc_mem_nhds (by norm_num) (by norm_num))
    exact hd.and (ev_imp.mpr fun hq => ev_imp.mpr fun hw =>
      positive_der hs hp hd (near_small (by
        simpa using (hy.snd.sub (near_n hp ho hz)).norm)) hq hw)
  obtain ⟨U,hU,he⟩ := exists_set_of_near (l := 𝓝 (0,o))
    (fun y : ℝ × V 3 => forward s p y.1 y.2) hn
  obtain ⟨c,hc,hU'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨o,c,hc,he.mono fun g v hv r hr => g (r,v) (hU' ?_)⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  exact max_le (by simpa [abs_of_nonneg hr.1] using hr.2) hv

structure PathGood (s : Slab) (p : V 4) (δ r : ℝ) (v : V 3) : Prop where
  here : s.here (path p r v)
  high : 3 ≤ Q (path p r v)
  away : δ ≤ s.φ (path p r v)
  stable : stableD p (r • v)

lemma path_good {s : Slab} {p : V 4} {δ c : ℝ} {v : V 3}
    (hs : ∀ q, region s.a s.b q → ContDiffAt ℝ 1 s.φ q)
    (hp : s.here p) (hq : 7/2 ≤ Q p) (hδ : δ ∈ Ioc 0 1) (hw : δ ≤ s.φ p)
    (hf : ∀ r ∈ Icc 0 c, forward s p r v) :
    ∀ r ∈ Icc 0 c, PathGood s p δ r v := by
  have hi := hp.1.inside
  have high (r) (hr : r ∈ Icc 0 c) : 3 ≤ Q (path p r v) := by
    rw [path, Q_patch hi]
    have hd := (hf r hr).1.2
    have hd' := baseD_pos hi (r • v)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have reg (r) (hr : r ∈ Icc 0 c) : region s.a s.b (path p r v) :=
    region_Q (by simpa using hi.t_pos) (by simpa using hp.1.1)
      (le_trans (by norm_num) (high r hr))
  have der (r) (hr : r ∈ Icc 0 c) :
      HasDerivAt (fun x => s.φ (path p x v)) (wallDerivative s p (r • v) v) r := by
    have hd : DifferentiableAt ℝ (s.φ ∘ patch p) (r • v) :=
      ((hs _ (reg r hr)).differentiableAt one_ne_zero).comp (f := patch p) _ (diff_patch hi _)
    exact hd.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x • v) _
      (by simpa using (hasDerivAt_id' r).smul_const v)
  intro r hr
  have he : δ ≤ s.φ (path p r v) := maintain der (fun x hx he =>
    (hf x hx).2 ⟨reg x hx,hδ.1.le.trans he.ge⟩ (he.le.trans hδ.2))
      (by simpa [path, patch_zero hi]) hr
  exact ⟨⟨reg r hr,hδ.1.le.trans he⟩,high r hr,he,(hf r hr).1⟩

/-! ### Sobolev on a cone

Use Taylor's formula, integrating also in the directions. We organize
this as a mean value theorem applied to the integral of a corrected field.
Its derivative has two powers of the dilation, more than offsetting
(in L2) the loss of volume when integrating on a shrunken patch. -/

section

def tailTerm (f : V 4 → ℝ) (p : V 4) :=
  f p - t p * pd 0 f p + t p ^ 2 / 2 * pd 0 (pd 0 f) p

def third (f : V 4 → ℝ) (p : V 4) :=
  t p ^ 2 / 2 * pd 0 (pd 0 (pd 0 f)) p

def moment (S : Set (V 3)) (f : V 4 → ℝ) (r : ℝ) :=
  ∫ v in S, tailTerm f (tx r v)

variable {f : V 4 → ℝ} {S : Set (V 3)}

lemma tail_reg {p : V 4} (hf : ContDiffAt ℝ 3 f p) :
    ContDiffAt ℝ 1 (tailTerm f) p ∧ ContinuousAt (third f) p := by
  have h₁ := hf.pd (m := 2) 0 (by norm_num)
  have h₂ := h₁.pd (m := 1) 0 (by norm_num)
  exact ⟨((hf.of_le (by norm_num)).sub (cd_t.mul (h₁.of_le (by norm_num)))).add
    (((cd_t.pow 2).div_const 2).mul h₂),
    (((cd_t.pow 2).div_const 2).mul (h₂.pd (m := 0) 0 (by norm_num))).continuousAt⟩

lemma tail_der {r : ℝ} {v : V 3} (hf : ContDiffAt ℝ 3 f (tx r v)) :
    HasDerivAt (fun x => tailTerm f (tx x v)) (third f (tx r v)) r := by
  have h₁ := hf.pd (m := 2) 0 (by norm_num)
  have h₂ := h₁.pd (m := 1) 0 (by norm_num)
  have d := hasDerivAt_tx_left (hf.differentiableAt (by norm_num))
  have d₁ := hasDerivAt_tx_left (h₁.differentiableAt (by norm_num))
  have d₂ := hasDerivAt_tx_left (h₂.differentiableAt (by norm_num))
  simp only [tailTerm,third,t_tx]
  convert! (d.sub ((hasDerivAt_id' r).mul d₁)).add
    ((((hasDerivAt_id' r).pow 2).div_const 2).mul d₂) using 1
  simp only [Pi.pow_apply]
  ring

lemma moment_mvt (hS : IsCompact S) {c : ℝ} (hc : 0 < c)
    (hf : ∀ r ∈ Icc 0 c, ∀ v ∈ S, ContDiffAt ℝ 3 f (tx r v)) :
    ∃ r ∈ Ioo 0 c, ∫ v in S, third f (tx r v) = (moment S f c - moment S f 0) / (c - 0) := by
  have hd (r) (hr : r ∈ Icc 0 c) :
      HasDerivAt (moment S f) (∫ v in S, third f (tx r v)) r := by
    have he : ∫ v in S, deriv (fun x => tailTerm f (tx x v)) r = ∫ v in S, third f (tx r v) :=
      setIntegral_congr_fun hS.measurableSet fun v hv => (tail_der (hf r hr v hv)).deriv
    rw [← he]
    refine hasDerivAt_setIntegral_compact hS ?_
    exact fun v hv => (tail_reg (hf r hr v hv)).1.comp (f := fun p => tx p.1 p.2)
      (r,v) (contDiffAt_fst.tx contDiffAt_snd)
  exact exists_hasDerivAt_eq_slope _ _ hc
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))

lemma compact_cs (hS : IsCompact S) (hv : 0 < volume.real S)
    {g : V 3 → ℝ} (hg : ContinuousOn g S) :
    (∫ x in S, g x)^2 ≤ volume.real S * ∫ x in S, g x ^ 2 := by
  have hh (w u : ℝ) :
      ∫ x in S, 2*w*u*g x ≤ ∫ x in S, w^2 + u^2*g x^2 :=
    setIntegral_mono_on ((continuousOn_const.mul hg).integrableOn_compact hS)
      ((continuousOn_const.add (continuousOn_const.mul (hg.pow 2))).integrableOn_compact hS)
      hS.measurableSet (fun x _ => by nlinarith [sq_nonneg (w-u*g x)])
  specialize hh (∫ x in S, g x) (volume.real S)
  rw [integral_add,
    setIntegral_const, integral_const_mul, integral_const_mul, smul_eq_mul] at hh
  · apply le_of_mul_le_mul_left _ hv
    linear_combination hh
  · exact integrableOn_const hS.measure_lt_top.ne
  · exact (continuousOn_const.mul (hg.pow 2)).integrableOn_compact hS

end

structure SmallMass (S : Set (V 3)) (g : Hy (V 3 → ℝ)) : Prop where
  integrable : Ev (IntegrableOn g S)
  nonneg : Ev (∀ x ∈ S, 0 ≤ g x)
  small : (∫ x in S, g x) ≺ 1

lemma SmallMass.cs {S : Set (V 3)} {g : Hy (V 3 → ℝ)} (h : SmallMass S g)
    (hS : IsCompact S) (hv : 0 < volume.real S)
    {f : Hy (V 3 → ℝ)} (hf : Ev (ContinuousOn f S))
    (hfg : ∀ x : Hy (V 3), Ev (x ∈ S) → f x ^ 2 ≲ g x) :
    (∫ x in S, f x) ≺ 1 := by
  have hi := set_integral_bound (f := fun x => f x ^ 2)
    (.of_forall hS.measurableSet)
    (hf.mono fun h => (h.pow 2).integrableOn_compact hS)
    h.integrable h.nonneg
    (fun x hx => by simpa [max_eq_right (sq_nonneg _)] using hfg x hx)
  have hn : Ev (0 ≤ ∫ x in S, f x ^ 2) := .of_forall (integral_nonneg fun x => sq_nonneg _)
  ugrow [hi,hn.mono (fun h => max_eq_right h),h.small,hf.mono fun h => compact_cs hS hv h]

/-- An L²-in-directions jet estimate. The mass is required small
for positive r only. -/
def RayJet (S : Set (V 3)) (f : Hy (V 4 → ℝ)) (r : Hy ℝ) :=
  ∃ g : Hy (V 3 → ℝ), (Ev (0 < r) → SmallMass S g) ∧
    ∀ v : Hy (V 3), Ev (v ∈ S) →
      ∃ A : Hy ℝ, JetAt .base 3 A f (tx r v) ∧ r^4*A^2 ≲ g v

section
variable {S : Set (V 3)} {f : Hy (V 4 → ℝ)} {c : ℝ}

lemma RayJet.cd {r : Hy ℝ} (h : RayJet S f r) :
    Ev (∀ v ∈ S, ContDiffAt ℝ 3 f (tx r v)) := by
  obtain ⟨g,-,he⟩ := h
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨A,hf,-⟩ := he v hv
  simpa using hf.cd

lemma RayJet.moment_small (h : RayJet S f c) (hc : 0 < c)
    (hS : IsCompact S) (hv : 0 < volume.real S) :
    moment S f c ≺ 1 := by
  have hd := h.cd
  obtain ⟨g,hg,he⟩ := h
  unfold moment
  refine (hg (.of_forall hc)).cs hS hv (hd.mono fun h v hv =>
    ((tail_reg (h v hv)).1.continuousAt.comp
      (continuousAt_const.tx continuousAt_id)).continuousWithinAt) ?_
  intro v hv
  obtain ⟨A,hf,ha⟩ := he v hv
  simp only [tailTerm,t_tx]
  have h₁ := hf.pd (k := 2) 0
  have h₂ := h₁.pd (k := 1) 0
  ugrow [Budget.bound_base.mp hf.val,Budget.bound_base.mp h₁.val,
    Budget.bound_base.mp h₂.val,hc,ha]

lemma RayJet.third_small {r : Hy ℝ} (h : RayJet S f r) (hr : Ev (0 < r))
    (hS : IsCompact S) (hv : 0 < volume.real S) :
    (∫ v in S, third f (tx r v)) ≺ 1 := by
  have hd := h.cd
  obtain ⟨g,hg,he⟩ := h
  refine (hg hr).cs hS hv (hd.mono fun h v hv =>
    ((tail_reg (h v hv)).2.comp (continuousAt_const.tx continuousAt_id)).continuousWithinAt) ?_
  intro v hv
  obtain ⟨A,hf,ha⟩ := he v hv
  simp only [third,t_tx]
  have hj := ((hf.pd (k := 2) 0).pd (k := 1) 0).pd (k := 0) 0
  ugrow [Budget.bound_base.mp hj.val,ha]

lemma cone_sobolev (hS : IsCompact S) (hv : 0 < volume.real S)
    (hc : 0 < c) (hf : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 c) → RayJet S f r)
    {a : Hy ℝ} (ha : Ev (∀ v, f (tx 0 v) = a)) :
    a ≺ 1 := by
  have he : Ev (moment S f 0 = volume.real S * a) := ha.mono fun h => by
    simp [moment,tailTerm,h]
  have hd : Ev (∀ r ∈ Icc 0 c, ∀ v ∈ S, ContDiffAt ℝ 3 f (tx r v)) :=
    ev_forall.mpr fun r => ev_imp.mpr fun hr => (hf r hr).cd
  obtain ⟨r,hr⟩ := ev_exists.mp (hd.mono fun h => moment_mvt hS hc h)
  have hr' := hr.mono fun g => g.1
  simp only [sub_zero] at hr
  ugrow [(hf c (.of_forall ⟨hc.le, le_rfl⟩)).moment_small hc hS hv,
    (hf r (hr'.mono fun g => Ioo_subset_Icc_self g)).third_small
      (hr'.mono fun g => g.1) hS hv, hr.mono (fun g => g.2), he, hc, hv]

end

/-! ### From slice energy to pointwise -/

def density (p : V 4) (F : V 4 → V 4) (r : ℝ) (v : V 3) :=
  |(fderiv ℝ (pathSpace p r) v).det| • F (tx (t p) (pathSpace p r v)) 0

lemma density_mass {S : Set (V 3)} (hs : MeasurableSet S)
    {p : V 4} (hp : Inside p) {F : V 4 → V 4} (hf : Localized F (t p))
    (hn : ∀ x, 0 ≤ F (tx (t p) x) 0) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (density p F r) S ∧ (∀ v, 0 ≤ density p F r v) ∧
      ∫ v in S, density p F r v ≤ flux F (t p) := by
  have hd (v) (_ : v ∈ S) := (path_diff hp r v).hasFDerivAt.hasFDerivWithinAt (s := S)
  have hi := (path_inj hp hr.ne').injOn (s := S)
  refine ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hi
    (fun x => F (tx (t p) x) 0)).mp (hf.integrable 0).integrableOn,
    fun v => mul_nonneg (abs_nonneg _) (hn _),?_⟩
  exact (integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hi
    (fun x => F (tx (t p) x) 0)).symm.le.trans
    (setIntegral_le_integral (hf.integrable 0) (Eventually.of_forall hn))

variable {r : Hy ℝ} {S : Set (V 3)}

lemma Through.density_small (h : Through m s N (t p)) (hp : Good p)
    (hδ : Ev (δ ∈ Ioc 0 1)) (hs : MeasurableSet S) (hr : Ev (0 < r)) :
    SmallMass S (density p (cut m s N δ) r) := by
  have he := (((hp.ev.and (h.live.localized hδ)).and (h.live.slice hδ)).and hr).mono
    fun g => density_mass hs g.1.1.1 g.1.1.2 g.1.2 g.2
  refine ⟨he.mono (fun g => g.1), he.mono (fun g v _ => g.2.1 v), ?_⟩
  exact Bound.trans_strict (.of_le (he.mono fun g => integral_nonneg g.2.1)
    (he.mono fun g => g.2.2)) (h.energy_small hδ)

/-- Energy amplitude in a patch. -/
def amp (m : Mode) (s : System ι ρ) (N : ℕ) (q : V 4) :=
  √(vol q * K m s N q 0)

lemma Active.amp_sq (h : Active m s N p) :
    amp m s N p ^ 2 ≐ vol p * K m s N p 0 := by
  unfold amp
  ugrow [h.slice,h.site.good.ev.mono fun g => vol_pos g]

omit [Fintype ι] [Fintype ρ] in
lemma Active.d_pos (h : Active m s N p) (i : ι) : Ev (0 < s.d i p) :=
  (h.wave i ⟨[],by simp⟩).wt.1

abbrev Probe (ι : Type) (N : ℕ) := ι × Word (N - 3) × Fin 4

def probe (s : System ι ρ) (i : Probe ι N) :=
  pd i.2.2 (Zpow i.2.1.1 (s.wave i.1))

lemma Active.probe_jet (h : Active m s N p) (i : Probe ι N) :
    J 3 (s.d i.1 p * amp m s N p) (probe s i) p := by
  rcases i with ⟨i,⟨I,hI⟩,a⟩
  have hp := h.site.good
  have ho := h.valid.order
  have hr : Reg (3+1) (Zpow I (s.wave i)) p :=
    Reg.Zpow (k := N+2) (h.regular.mono fun g => g.wave i) _ (by omega)
  change J 3 (s.d i p * amp m s N p) (pd a (Zpow I (s.wave i))) p
  refine (J.grad_of_word hp hr ?_).apply a
  intro I' hI' b
  have hl : (I' ++ I).length ≤ N := by rw [List.length_append]; omega
  simp only [← Zpow_append, Real.norm_eq_abs]
  have hb := h.slice_wave i _ hl
  have he := h.amp_sq
  unfold volWt at hb
  unfold vol at he
  change |grad (Zpow (I' ++ I) (s.wave i)) p b| ≲ _
  ugrow [he,hb,h.d_pos i,hp.Q_pos,hp.t_pos,b_apply (grad (Zpow (I' ++ I) (s.wave i)) p) b]

private lemma cost_patch_le {w : Cost} {u : ℝ} (hu : 0 < u) (hw : w.WaveOk m u)
    {p : V 4} {z : V 3} (hp : Inside p) (hd : stableD p z) :
    w.val (patch p z) ≤ 4 * w.val p := by
  have hr := hw.Q_range
  have hb : -w.β ∈ Icc (-1) 1 := by
    rcases hr with ⟨hl,hr⟩
    split_ifs at * <;> constructor <;> linarith
  have h0 := pow_pos (baseD_pos hp z) 2
  have he : w.val (patch p z) = (baseD p z^2) ^ (-w.β) * w.val p := by
    unfold Cost.val Cost.atPair
    rw [time_patch, Q_patch hp, Real.div_rpow hp.Q_pos.le h0.le, Real.rpow_neg h0.le]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (w.val_pos hp hw.pos).le
  rcases le_total 1 (baseD p z ^ 2) with h|h
  · refine (Real.rpow_le_rpow_of_exponent_le h hb.2).trans ?_
    rw [Real.rpow_one]; nlinarith [hd.1,hd.2]
  · refine (Real.rpow_le_rpow_of_exponent_ge h0 h hb.1).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ h0 (by norm_num)]; nlinarith [hd.1]

def insertDir (w : V 4) := tx 0 (t w • sp w)

def testField (s : System ι ρ) (p : V 4) (i : Probe ι N) (w : V 4) :=
  (s.d i.1 p)⁻¹ • probe s i (chart p (insertDir w))

lemma jet_insertDir {c : ℝ} (hS : IsCompact S) (hv : Ev (v ∈ S)) (hr : Ev (r ∈ Icc 0 c)) :
    JetAt .base 3 1 insertDir (tx r v) :=
  JetAt.of_compact ((isCompact_Icc.prod hS).image (continuous_fst.tx continuous_snd))
    (fun _ _ => contDiffAt_const.tx (cd_t.smul contDiff_sp.contDiffAt))
    ((hr.and hv).mono fun g => ⟨(r,v),g,rfl⟩)

lemma Active.test_jet (hp : Good p) (h : Active m s N (path p r v))
    (hd : Ev (stableD p (r • v)))
    (hi : JetAt .base 3 1 insertDir (tx r v)) (i : Probe ι N) :
    JetAt .base 3 (amp m s N (path p r v)) (testField s p i) (tx r v) := by
  have hj : J 3 (s.d i.1 (path p r v) * amp m s N (path p r v))
      (probe s i) (chart p (insertDir (tx r v))) := by
    simpa [insertDir,path,patch] using h.probe_jet i
  have hk := hi.comp_left (hj.shift hp (.of_forall (by simp [insertDir]))
    (by simp [insertDir]; ugrow []) (by
      simpa [insertDir,baseD] using
        show (baseD p (r • v))⁻¹ ≲ 1 by ugrow [stableD_est hd])) (.const _)
  refine (hk.const_smul (B := (s.d i.1 p)⁻¹) ?_).mono ?_
  · apply Budget.bound_base.mpr; ugrow []
  · have hc : Ev (s.d i.1 (path p r v) ≤ 4 * s.d i.1 p) :=
      (((h.site.pos.and (h.wave i.1 ⟨[],by simp⟩).cost).and hp.ev).and hd).mono fun g =>
        cost_patch_le g.1.1.1 g.1.1.2 g.1.2 g.2
    apply Budget.bound_base.mpr
    ugrow [hc,h.d_pos i.1]

lemma Active.amp_cost {c : ℝ} (hp : Good p) (h : Active m s N (path p r v))
    (hr : Ev (r ∈ Icc 0 c)) (hδ : Ev (δ ∈ Ioc 0 1))
    (hf : Ev (PathGood s.slab p δ r v)) :
    r^4 * amp m s N (path p r v)^2 ≲ density p (cut m s N δ) r v := by
  have he : Ev (density p (cut m s N δ) r v =
      |r^3 * (vol (path p r v) / baseD p (r • v)^3)| * K m s N (path p r v) 0) := by
    filter_upwards [hp.ev,hf,hδ] with _ hp hf hδ
    have ht : tx (t p) (pathSpace p r v) = path p r v :=
      t_sp_ext (by simp) (by rw [sp_tx]; rfl)
    rw [density, det_path hp, ht, cut_eq hf.high hδ.1 hf.away]
    rfl
  ugrow [he,h.amp_sq,stableD_est (hf.mono fun g => g.stable),
    hr.mono (fun g => g.1),hr.mono (fun g => g.2)]

lemma Through.cone_bound {c : ℝ} (h : Through m s N (t p)) (hp : Good p)
    (hδ : Ev (δ ∈ Ioc 0 1)) (hc : 0 < c)
    (hS : IsCompact S) (hv : 0 < volume.real S)
    (hf : Ev (∀ v ∈ S, ∀ r ∈ Icc 0 c, PathGood s.slab p δ r v))
    (i : Probe ι N) :
    (s.d i.1 p)⁻¹ * probe s i p ≺ 1 := by
  refine cone_sobolev (f := testField s p i) hS hv hc (fun r hr =>
    ⟨density p (cut m s N δ) r, h.density_small hp hδ hS.measurableSet, fun v hv => ?_⟩) ?_
  · have hg := ((hf.and hv).and hr).mono fun g => g.1.1 v g.1.2 r g.2
    have ha := h.active (hg.mono fun g => g.here) (.of_forall (by simp))
    exact ⟨amp m s N (path p r v), ha.test_jet hp (hg.mono fun g => g.stable)
      (jet_insertDir hS hv hr) i,
      ha.amp_cost hp hr hδ hg⟩
  · exact hp.ev.mono fun hp v => by simp [testField, insertDir, hp.chart_zero]

lemma Through.interior (h : Through m s N (t p)) (hp : Ev (s.slab.here p))
    (he : Ev (¬ nearEdge p)) (hw : Ev (0 < s.slab.φ p)) (i : Probe ι N) :
    probe s i p ≺ s.d i.1 p := by
  have ha := h.active hp (.of_forall le_rfl)
  have hg := ha.site.good
  obtain ⟨o,c,hc,hf⟩ := cone h.valid.sector hg
  let δ : Hy ℝ := min 1 (s.slab.φ p)
  have hδ : Ev (δ ∈ Ioc 0 1) :=
    hw.mono fun g => ⟨lt_min zero_lt_one g,min_le_left ..⟩
  have hv : 0 < volume.real (Metric.closedBall o c) := by
    rw [Measure.real,Real.volume_pi_closedBall _ hc.le,ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hf' : Ev (∀ v ∈ Metric.closedBall o c, ∀ r ∈ Icc 0 c, PathGood s.slab p δ r v) := by
    filter_upwards [hf,h.valid.sector.smooth,h.live.late 8,hp,he,hδ] with _ hf hs ht hp he hδ v hv
    exact path_good hs hp (interior_Q ht he) hδ (min_le_right ..) (hf v hv)
  ugrow [h.cone_bound hg hδ hc (isCompact_closedBall _ _) hv hf' i, ha.d_pos i.1]

end

/-! ## Closing the bootstrap

To display the continuity argument we use a strict bootstrap
`boot`. At the earliest violation of an inequality, we find an
earlier interior point where the inequality with factor one half
already fails. This contradicts the improvement, which we have
on any interval on which boot holds. For finding the earlier point
we can perturb radially outward and to earlier times, even on the
sector wall. -/

lemma compact_region (a b : ℝ) : IsCompact {p | region a b p} := by
  have ht : Continuous t := continuous_iff_continuousAt.mpr fun _ => diff_t.continuousAt
  refine (isCompact_closedBall 0 b).of_isClosed_subset
    ((isClosed_Icc.preimage ht).inter
      (isClosed_le (continuous_rad.comp continuous_sp) (ht.sub continuous_const))) ?_
  intro p hp
  change region a b p at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have he : ‖p‖ = max ‖t p‖ ‖sp p‖ := by simpa [t] using norm_tx (t p) (sp p)
  rw [he,Real.norm_of_nonneg hp.inside.t_pos.le]
  exact max_le hp.1.2 ((norm_le_rad _).trans (hp.inside.le.trans hp.1.2))

lemma compact_level {S : Set (V 4)} (hS : IsCompact S) {f : V 4 → ℝ}
    (hf : ContinuousOn f S) : IsCompact {p ∈ S | 0 ≤ f p} :=
  hS.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici)
    inter_subset_left

lemma earlier {s : Slab} {p : V 4} (hp : s.here p)
    (ht : s.a < t p) (he : ¬ nearEdge p)
    (hd : DifferentiableAt ℝ s.φ p)
    (hn : s.φ p ≤ 1 → 0 < grad s.φ p ⬝ᵥ tx 0 (n p))
    {P : V 4 → Prop} (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q, s.here q ∧ t q < t p ∧ ¬ nearEdge q ∧ 0 < s.φ q ∧ P q := by
  let u := fun r : ℝ => tx (t p - r^2) (sp p + r • n p)
  have h0 : u 0 = p := by simp [u,t]
  have hder : HasDerivAt u (tx 0 (n p)) 0 := by
    apply HasDerivAt.tx
    · simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).const_sub (t p))
    · simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (n p)).const_add (sp p))
  have hu : Tendsto u (𝓝[>] 0) (𝓝 p) := h0 ▸ hder.continuousAt.continuousWithinAt
  have hw : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < s.φ (u r) := by
    rcases hp.2.eq_or_lt with h|h
    · have hv := hd.hasFDerivAt
      rw [← h0] at hv
      have hf := hv.comp_hasDerivAt _ hder
      rw [h0, ← grad_dot] at hf
      simpa [h0, ← h] using right_rise hf (hn (by rw [← h]; norm_num))
    · exact (hd.continuousAt.tendsto.comp hu).eventually (lt_mem_nhds h)
  have hb : ∀ᶠ q in 𝓝 p, rad (sp q) < t q - 2 :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually_lt
      (diff_t.continuousAt.sub continuousAt_const) (lt_of_not_ge he)
  obtain ⟨r,hw,hP,hb,hr,hl⟩ := (hw.and ((hu.eventually hP).and ((hu.eventually hb).and
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((diff_t.continuousAt.tendsto.comp hu).eventually (le_mem_nhds ht)))))).exists
  have hlt : t (u r) < t p := by
    rw [t_tx]
    exact sub_lt_self _ (pow_pos (show 0 < r from hr) _)
  exact ⟨u r, ⟨⟨⟨hl,hlt.le.trans hp.1.1.2⟩, by linarith⟩, hw.le⟩, hlt,hb.not_ge,hw,hP⟩

variable {ι ρ : Type} {N : ℕ}

/-- Strict bootstrap claim at p. -/
def boot (s : System ι ρ) (N : ℕ) (p : V 4) :=
  ∀ i : Probe ι N, |probe s i p| < s.d i.1 p

def bootstrap (s : System ι ρ) (N : ℕ) (a : ℝ) :=
  ∀ p, s.slab.here p → t p ≤ a → boot s N p

lemma Regular.cont_probe {s : System ι ρ} {p : V 4} (h : Regular s N p) (i : Probe ι N) :
    ContinuousAt (probe s i) p :=
  ((h.reg_word _ _ (i.2.1.2.trans (Nat.sub_le ..))).pd (m := 1) _ (by norm_num)).continuousAt

lemma close_boot [Fintype ι] {s : System ι ρ}
    (hr : ∀ p, s.slab.here p → Regular s N p)
    (hs : ∀ p, region s.slab.a s.slab.b p → ContDiffAt ℝ 1 s.slab.φ p)
    (hn : ∀ p, s.slab.here p → s.slab.φ p ≤ 1 →
      0 < grad s.slab.φ p ⬝ᵥ tx 0 (n p))
    (hd : ∀ p, s.slab.here p → ∀ i, 0 < s.d i p)
    (hb : ∀ p, s.slab.here p → (t p = s.slab.a ∨ nearEdge p) → boot s N p)
    (hf : ∀ p, s.slab.here p → bootstrap s N (t p) → ¬ nearEdge p → 0 < s.slab.φ p →
      ∀ i : Probe ι N, |probe s i p| ≤ s.d i.1 p / 2) :
    ∀ p, s.slab.here p → boot s N p := by
  have hk : IsCompact {p | s.slab.here p} :=
    compact_level (compact_region _ _) (fun p hp => (hs p hp).continuousAt.continuousWithinAt)
  have hc (i) (p) (hp : s.slab.here p) : ContinuousAt (s.d i) p :=
    ((s.waveCost i).cd hp.1.inside).continuousAt
  have hk' : IsCompact {p | s.slab.here p ∧ ¬ boot s N p} := by
    have he : {p | s.slab.here p ∧ ¬ boot s N p} =
        ⋃ i : Probe ι N, {p | s.slab.here p ∧ 0 ≤ |probe s i p| - s.d i.1 p} := by
      ext; simp [boot, exists_and_left]
    rw [he]
    exact isCompact_iUnion fun i => compact_level hk (fun p hp =>
      (((hr p hp).cont_probe i).abs.sub (hc _ p hp)).continuousWithinAt)
  intro v hv
  by_contra h
  obtain ⟨p,⟨hp,hfail⟩,hm⟩ := hk'.exists_isMinOn ⟨v,hv,h⟩ (f := t)
    (fun _ _ => diff_t.continuousAt.continuousWithinAt)
  have ht : s.slab.a < t p :=
    hp.1.1.1.lt_of_ne (fun he => hfail (hb p hp (.inl he.symm)))
  have he : ¬ nearEdge p := fun he => hfail (hb p hp (.inr he))
  obtain ⟨i,hi⟩ := not_forall.mp hfail
  have hP : ∀ᶠ q in 𝓝 p, s.d i.1 q / 2 < |probe s i q| :=
    ((hc _ p hp).div_const _).eventually_lt ((hr p hp).cont_probe i).abs
      ((half_lt_self (hd p hp _)).trans_le (not_lt.mp hi))
  obtain ⟨q,hq,hlt,heq,hw,hg⟩ :=
    earlier hp ht he ((hs _ hp.1).differentiableAt one_ne_zero) (hn p hp) hP
  refine hg.not_ge (hf q hq ?_ heq hw i)
  intro x hx hh
  by_contra hx'
  exact (hh.trans_lt hlt).not_ge (hm ⟨hx,hx'⟩)

lemma low_of_boot {s : Hy (System ι ρ)} {p : Hy (V 4)}
    (hb : Ev (boot s N p)) : Low s N p := by
  intro i I hI j
  have he : Ev (|pd j (Zpow I (s.wave i)) p| < s.d i p) :=
    hb.mono fun h => h (i,⟨I,hI⟩,j)
  ugrow [he]

namespace Valid
variable {s : Hy (System ι ρ)} {m : Mode} (h : Valid s N m) {p : Hy (V 4)}
include h

lemma through {a : Hy ℝ} (ha : Ev (a ∈ Icc s.slab.a s.slab.b))
    (hb : Ev (bootstrap s N a)) : Through m s N a :=
  ⟨h,ha,fun hp ht => ⟨h,hp,h.response hp fun q hq he =>
    low_of_boot ((((hb.and hq).and he).and ht).mono fun g =>
      g.1.1.1 q g.1.1.2 (g.1.2.le.trans g.2))⟩⟩

lemma positive : Ev (∀ p, s.slab.here p → ∀ i, 0 < s.d i p) :=
  h.weights.mono fun hw _ hp i => Cost.val_pos _ hp.1.inside ((hw _ hp.1.1).2.1 i).pos

lemma d_pos (hp : Ev (s.slab.here p)) (i : ι) : Ev (0 < s.d i p) :=
  (h.positive.and hp).mono fun g => g.1 p g.2 i

variable [Fintype ι]

lemma boundary :
    Ev (∀ p, s.slab.here p → (t p = s.slab.a ∨ nearEdge p) → boot s N p) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun he =>
    eventually_all.mpr ?_
  rintro ⟨i,⟨I,hI⟩,j⟩
  change Ev (|pd j (Zpow I (s.wave i)) p| < s.d i p)
  ugrow [(h.wave hp he i I (hI.trans (Nat.sub_le ..))).der j,h.d_pos hp i,
    (h.small (hp.mono fun hp => hp.1.1)).1]

variable [Fintype ρ]

lemma improve : Ev (∀ p, s.slab.here p → bootstrap s N (t p) → ¬ nearEdge p →
    0 < s.slab.φ p → ∀ i : Probe ι N, |probe s i p| ≤ s.d i.1 p / 2) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun hb =>
    ev_imp.mpr fun he => ev_imp.mpr fun hw => eventually_all.mpr fun i => ?_
  change Ev (|probe s i p| ≤ s.d i.1 p / 2)
  ugrow [(h.through (hp.mono fun g => g.1.1) hb).interior hp he hw i,h.d_pos hp i.1]

lemma boot_all : Ev (∀ p, s.slab.here p → boot s N p) := by
  obtain ⟨c,hc,hn⟩ := h.sector.lower
  filter_upwards [h.regular,h.sector.smooth,hn,h.positive,h.boundary,h.improve]
    with _ hr hs hn hd hb hf
  exact close_boot hr hs (fun p hp he =>
    pos_of_mul_pos_right (hc.trans_le (hn p hp he)) hp.1.inside.Q_pos.le) hd hb hf

end Valid

public theorem estimate : Estimate where
  low h p hp := low_of_boot ((h.boot_all.and hp).mono fun g => g.1 p g.2)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.LR.Energy.estimate

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy
