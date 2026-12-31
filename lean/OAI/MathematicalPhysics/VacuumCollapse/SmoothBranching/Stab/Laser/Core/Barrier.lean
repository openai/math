module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserCoreEnergy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finite propagation estimate

We use a shrinking spacelike cap and allow additionally cutting the
region by a barrier. The two uses are:

* uniqueness and support for classical solutions in radar coordinates;
* a finite (not initially polynomial) wave energy estimate in the
  proof of polynomial propagation, including near taper boundaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open Filter Set MeasureTheory

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WJ Gauge Ultra

sb_fix_matrix

local notation "X4" => V 4
local notation "M4" => Mat 4 4
local notation "Div" => Gate.currentDiv

/-- Cylinder with orientation and barrier. -/
structure Box where
  a : ℝ
  b : ℝ
  z : V 3
  r : ℝ
  σ : ℝ
  ρ : X4 → ℝ

namespace Box

def K (B : Box) := txProd (Icc B.a B.b) (Metric.closedBall B.z B.r)

def interior (B : Box) := txProd (Ioo B.a B.b) (Metric.ball B.z B.r)

def start (B : Box) := if B.σ = 1 then B.a else B.b

def rise (B : Box) := B.r^2 / 4 / (B.b - B.a)

def cap (B : Box) (x : X4) :=
  ∑ i, (x i.succ - B.z i)^2 + B.rise * (B.σ * (x 0 - B.start)) - B.r^2 / 2

def D (B : Box) :=
  B.interior ∩ {x | B.cap x < 0} ∩ {x | B.ρ x < 0}

structure Valid (B : Box) : Prop where
  lt : B.a < B.b
  pos : 0 < B.r
  sign : B.σ = 1 ∨ B.σ = -1
  cd : ∀ x ∈ B.K, ContDiffAt ℝ 1 B.ρ x

variable {B : Box} {x : X4}

theorem compact : IsCompact B.K := isCompact_txProd isCompact_Icc (isCompact_closedBall ..)

theorem open_interior : IsOpen B.interior := isOpen_txProd isOpen_Ioo Metric.isOpen_ball

theorem subset : B.interior ⊆ B.K :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, Metric.ball_subset_closedBall h.2⟩

theorem small : B.D ⊆ B.K := fun _ h => subset h.1.1

theorem cap_cd : ContDiff ℝ 1 B.cap := by unfold cap; fun_prop

namespace Valid

variable (h : B.Valid)
include h

theorem start_mem : B.start ∈ Icc B.a B.b := by
  unfold start; split <;> simpa using h.lt.le

theorem open_D : IsOpen B.D := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact inter_mem (inter_mem (open_interior.mem_nhds hx.1.1)
    ((cap_cd.continuous.tendsto x) (gt_mem_nhds hx.1.2)))
    ((h.cd x (small hx)).continuousAt (gt_mem_nhds hx.2))

theorem rise_mem (t : ℝ) (ht : t ∈ Icc B.a B.b) :
    B.rise * (B.σ * (t - B.start)) ∈ Icc 0 (B.r^2 / 4) := by
  have e : B.σ * (t - B.start) ∈ Icc 0 (B.b - B.a) := by
    obtain ⟨l,r⟩ := ht
    rcases h.sign with s|s <;> norm_num [s,start] <;> constructor <;> linarith
  have l := sub_pos.mpr h.lt
  unfold rise
  exact ⟨mul_nonneg (by positivity) e.1, (mul_le_mul_of_nonneg_left e.2
    (by positivity)).trans_eq (div_mul_cancel₀ _ l.ne')⟩

theorem core (ht : x 0 ∈ Ioo B.a B.b) (hz : sp x ∈ Metric.ball B.z (B.r/4))
    (hp : B.ρ x < 0) : x ∈ B.D := by
  refine ⟨⟨⟨ht, Metric.ball_subset_ball (by linarith [h.pos]) hz⟩, ?_⟩, hp⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have e : ∑ i, (x i.succ - B.z i)^2 ≤ ∑ _i : Fin 3, (B.r/4)^2 :=
    Finset.sum_le_sum fun i _ => sq_le_sq.mpr
      ((norm_le_pi_norm (sp x - B.z) i).trans (hz.le.trans (le_abs_self _)))
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  change B.cap x < 0
  unfold cap
  nlinarith [h.pos,(h.rise_mem _ (Ioo_subset_Icc_self ht)).2]

theorem side (ht : x 0 ∈ Icc B.a B.b) (hq : B.cap x ≤ 0) :
    sp x ∈ Metric.ball B.z B.r := by
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff h.pos]
  intro i
  rw [← sq_lt_sq₀ (norm_nonneg _) h.pos.le, Real.norm_eq_abs,sq_abs]
  have e := (h.rise_mem _ ht).1
  apply lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (x i.succ - B.z i)^2)
    (by intros; positivity) (Finset.mem_univ i))
  unfold cap at hq
  nlinarith [h.pos]

theorem cap_out (hx : x ∈ B.K) (v : X4)
    (speed : 24 * (B.b - B.a) * ‖v‖ ≤ B.r * v 0) :
    0 ≤ B.σ * fderiv ℝ B.cap x v := by
  have d : fderiv ℝ B.cap x v =
      ∑ i, 2 * (x i.succ - B.z i) * v i.succ + B.rise * (B.σ * v 0) := by
    unfold cap
    simp (disch := fun_prop) [fderiv_fun_add, fderiv_fun_sum, fderiv_fun_pow,
      fderiv_sub_const,fderiv_const_mul, fderiv_apply]
  have e : |∑ i, 2 * (x i.succ - B.z i) * v i.succ| ≤ ∑ _i : Fin 3, 2 * B.r * ‖v‖ := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have p : |x i.succ - B.z i| ≤ B.r :=
      (norm_le_pi_norm (sp x - B.z) i).trans
        (by simpa [Metric.mem_closedBall,dist_eq_norm] using hx.2)
    exact mul_le_mul (by gcongr) (norm_le_pi_norm v i.succ) (abs_nonneg _)
      (mul_nonneg (by norm_num) h.pos.le)
  have r : 6 * B.r * ‖v‖ ≤ B.rise * v 0 := by
    unfold rise
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h.lt)]
    nlinarith [mul_le_mul_of_nonneg_left speed h.pos.le]
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  rw [d]
  rcases h.sign with s|s <;> rw [s] <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]

end Valid

open Real (smoothTransition)

def ramp (n : ℕ) (s : ℝ) := smoothTransition (-(n : ℝ) * s)

theorem ramp_cd (n : ℕ) : ContDiff ℝ 1 (ramp n) :=
  smoothTransition.contDiff (n := 1) |>.comp (contDiff_const.mul contDiff_id)

theorem ramp_one (s : ℝ) (hs : s < 0) : ∀ᶠ n in atTop, ramp n s = 1 := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * -s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n e
  exact smoothTransition.one_of_one_le (by simpa using e)

theorem ramp_zero {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : ramp n s = 0 :=
  smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs)

theorem ramp_anti (n : ℕ) : Antitone (ramp n) := by
  intro a b h
  exact smoothTransition.monotone
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity)))

theorem ramp_out {f : X4 → ℝ} (n : ℕ) (hf : DifferentiableAt ℝ f x)
    {v : X4} (he : 0 ≤ fderiv ℝ f x v) :
    fderiv ℝ (ramp n ∘ f) x v ≤ 0 := by
  rw [fderiv_comp x ((ramp_cd _).differentiable (by decide) _) hf,
    ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos he (ramp_anti n).deriv_nonpos

def cut (B : Box) (n : ℕ) := (ramp n ∘ B.cap) * (ramp n ∘ B.ρ)

variable {n : ℕ}

theorem cut_zero (hx : 0 ≤ B.cap x ∨ 0 ≤ B.ρ x) : B.cut n x = 0 := by
  rcases hx with h|h <;> simp [cut,ramp_zero h]

theorem cut_nonneg : 0 ≤ B.cut n x :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem cut_le : B.cut n x ≤ 1 :=
  (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
    (smoothTransition.le_one _)

theorem cut_one (hx : x ∈ B.D) : ∀ᶠ n in atTop, B.cut n x = 1 := by
  filter_upwards [ramp_one _ hx.1.2,ramp_one _ hx.2] with n hc hr
  simp [cut,hc,hr]

namespace Valid

variable (h : B.Valid)
include h

theorem cut_cd (hx : x ∈ B.K) : ContDiffAt ℝ 1 (B.cut n) x :=
  (((ramp_cd n).comp cap_cd).contDiffAt).mul
    ((ramp_cd n).comp_contDiffAt _ (h.cd x hx))

theorem cut_out (hx : x ∈ B.K) {v : X4}
    (speed : 24 * (B.b - B.a) * ‖v‖ ≤ B.r * v 0)
    (out : 0 ≤ B.σ * fderiv ℝ B.ρ x v) :
    B.σ * fderiv ℝ (B.cut n) x v ≤ 0 := by
  have c := (cap_cd (B := B)).differentiable (by decide) x
  have g := (h.cd x hx).differentiableAt (by decide)
  have d := (ramp_cd n).differentiable (by decide)
  rw [← smul_eq_mul, ← map_smul, cut,
    fderiv_mul ((d _).comp _ c) ((d _).comp _ g)]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
      (ramp_out n g (by simpa)))
    (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
      (ramp_out n c (by simpa using h.cap_out hx v speed)))

theorem cut_offside (ht : x 0 ∈ Icc B.a B.b) (hx : x ∉ B.K) :
    B.cut n =ᶠ[𝓝 x] 0 := by
  have c : 0 < B.cap x :=
    lt_of_not_ge fun e => hx ⟨ht,Metric.ball_subset_closedBall (h.side ht e)⟩
  exact ((cap_cd.continuous.tendsto x).eventually (lt_mem_nhds c)).mono fun y e =>
    cut_zero (.inl (le_of_lt e))

end Valid
end Box

theorem extend_test {a b : ℝ} {n : ℕ∞ω} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : X4 → E} {K : Set X4} (k : IsCompact K)
    (c : ∀ x ∈ K, ContDiffAt ℝ n u x)
    (z : ∀ x ∈ slab4 (Icc a b), x ∉ K → u =ᶠ[𝓝 x] 0) :
    ∃ v : X4 → E, TestField n a b v ∧ ∀ x ∈ slab4 (Icc a b), v =ᶠ[𝓝 x] u := by
  obtain ⟨r, hr⟩ := k.isBounded.subset_ball (0 : X4)
  let v := (Metric.ball (0 : X4) r).indicator u
  have e (x) (hx : x ∈ slab4 (Icc a b)) : v =ᶠ[𝓝 x] u := by
    by_cases d : x ∈ K
    · exact (Metric.isOpen_ball.eventually_mem (hr d)).mono fun y hy => indicator_of_mem hy u
    · exact (z x hx d).mono fun y hy => by simp [v,indicator,hy]
  refine ⟨v, ⟨?_, ?_⟩, e⟩
  · intro x hx
    refine .congr_of_eventuallyEq ?_ (e x hx)
    by_cases d : x ∈ K
    · exact c _ d
    · exact contDiffAt_const.congr_of_eventuallyEq (z x hx d)
  · exact .of_support_subset_isCompact (isCompact_closedBall ..)
      ((support_indicator_subset ..).trans Metric.ball_subset_closedBall)

theorem bulk_Ioo (a b : ℝ) :
    bulkμ a b = volume.restrict (slab4 (Ioo a b)) := by
  unfold bulkμ
  rw [← (measure_slab4 _).map_eq, ← (measure_slab4 _).map_eq,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem bulk_interior (a b : ℝ) : ∀ᵐ x ∂bulkμ a b, x 0 ∈ Ioo a b := by
  rw [bulk_Ioo]
  exact ae_restrict_mem (s := slab4 (Ioo a b))
    (measurableSet_Ioo.preimage (measurable_pi_apply _))

theorem div_congr {J H : X4 → X4} {x} (e : J =ᶠ[𝓝 x] H) : Div J x = Div H x := by
  unfold Gate.currentDiv
  apply Finset.sum_congr rfl
  intro i _
  have d : (fun x => J x i) =ᶠ[𝓝 x] fun x => H x i :=
    e.mono fun _ h => congrFun h i
  rw [d.fderiv_eq]

theorem div_continuous {J : X4 → X4} {x} (c : ContDiffAt ℝ 1 J x) :
    ContinuousAt (Div J) x := by
  unfold Gate.currentDiv
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
  apply ContDiffAt.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ _).comp_contDiffAt _ c).pd i le_rfl

namespace Box

structure Current (B : Box) (J : X4 → X4) : Prop extends B.Valid where
  cdJ : ∀ x ∈ B.K, ContDiffAt ℝ 1 J x
  init : ∀ x ∈ B.K, x 0 = B.start → J x = 0
  nonneg : ∀ x ∈ B.K, 0 ≤ J x 0
  speed : ∀ x ∈ B.K, 24 * (B.b - B.a) * ‖J x‖ ≤ B.r * J x 0
  out : ∀ x ∈ B.K, 0 ≤ B.σ * fderiv ℝ B.ρ x (J x)

variable {B : Box} {J : X4 → X4}

theorem integrable {f : X4 → ℝ} (c : ∀ x ∈ B.K, ContinuousAt f x) : IntegrableOn f B.D :=
  ((show ContinuousOn f B.K from fun _ hx =>
    (c _ hx).continuousWithinAt).integrableOn_compact compact).mono_set small

namespace Current

variable (h : B.Current J)
include h

theorem green_cut (n : ℕ) :
    0 ≤ ∫ x in B.D, B.cut n x * (B.σ * Div J x) := by
  obtain ⟨H,test,e⟩ := extend_test (a := B.a) (b := B.b) compact
    (fun x hx => (h.cut_cd (n := n) hx).smul (h.cdJ _ hx))
    (fun _ ht hx => (h.cut_offside (n := n) ht hx).mono fun _ z => by simp [z])
  have hz (x) (ht : x 0 ∈ Icc B.a B.b) (hx : x ∉ B.K) : H =ᶠ[𝓝 x] 0 :=
    (e _ ht).trans ((h.cut_offside (n := n) ht hx).mono fun _ z => by simp [z])
  have flux_pos (t) (ht : t ∈ Icc B.a B.b) : 0 ≤ ∫ y, flux H t y := by
    apply integral_nonneg
    intro y
    have et : tx t y 0 ∈ Icc B.a B.b := by simpa
    change 0 ≤ H (tx t y) 0
    by_cases hx : tx t y ∈ B.K
    · rw [(e _ et).eq_of_nhds]
      exact mul_nonneg cut_nonneg (h.nonneg _ hx)
    · rw [(hz _ et hx).eq_of_nhds]
      exact le_rfl
  have fi : flux H B.start = 0 := by
    funext y
    have et : tx B.start y 0 ∈ Icc B.a B.b := by simpa using h.start_mem
    change H (tx B.start y) 0 = 0
    by_cases hx : tx B.start y ∈ B.K
    · rw [(e _ et).eq_of_nhds]
      simp [h.init _ hx (tx_zero ..)]
    · rw [(hz _ et hx).eq_of_nhds]; rfl
  have hp : 0 ≤ ∫ x, B.σ * Div H x ∂bulkμ B.a B.b := by
    rw [integral_const_mul,test.integral h.lt.le]
    rcases h.sign with s|s
    · have f : flux H B.a = 0 := by simpa [start,s] using fi
      simpa [s,f] using flux_pos _ (right_mem_Icc.mpr h.lt.le)
    · have f : flux H B.b = 0 := by simpa [start,s, show (-1 : ℝ) ≠ 1 by norm_num] using fi
      simpa [s,f] using flux_pos _ (left_mem_Icc.mpr h.lt.le)
  have m := h.open_D.measurableSet
  have μ : (bulkμ B.a B.b).restrict B.D = volume.restrict B.D := by
    rw [Measure.restrict_restrict m,inter_eq_self_of_subset_left
      (show B.D ⊆ slab4 (Icc B.a B.b) from fun _ d => (small d).1)]
  rw [← μ,← integral_indicator m]
  apply hp.trans (integral_mono_ae (test.div.integrable.const_mul _) ?_ ?_)
  · rw [integrable_indicator_iff m]
    unfold IntegrableOn
    rw [μ]
    exact integrable fun _ hx => (h.cut_cd hx).continuousAt.mul
      (continuousAt_const.mul (div_continuous (h.cdJ _ hx)))
  · filter_upwards [bulk_interior B.a B.b] with x hx
    have tx := Ioo_subset_Icc_self hx
    by_cases k : x ∈ B.K
    · have dh : B.σ * Div H x ≤ B.cut n x * (B.σ * Div J x) := by
        have eq := Gate.currentDiv_smul
          ((h.cut_cd (n := n) k).differentiableAt (by decide))
          ((h.cdJ _ k).differentiableAt (by decide))
        rw [(div_congr (e x tx)).trans eq]
        linarith [h.cut_out (n := n) k (h.speed _ k) (h.out _ k)]
      by_cases d : x ∈ B.D
      · simpa [d]
      · have z : B.cut n x = 0 := cut_zero (by
          by_contra! bad
          exact d ⟨⟨⟨hx,h.side tx bad.1.le⟩,bad.1⟩,bad.2⟩)
        simpa [d,z] using dh
    · have d : x ∉ B.D := fun d => k (small d)
      simp [div_vanish (hz _ tx k), d]

theorem green : 0 ≤ ∫ x in B.D, B.σ * Div J x := by
  have c x (hx : x ∈ B.K) : ContinuousAt (fun y => B.σ * Div J y) x :=
    continuousAt_const.mul (div_continuous (h.cdJ _ hx))
  refine ge_of_tendsto'
    (tendsto_integral_of_dominated_convergence
      (fun x => ‖B.σ * Div J x‖) ?_ (integrable fun _ hx => (c _ hx).norm) ?_ ?_)
    h.green_cut
  · exact fun n => (integrable fun _ hx => (h.cut_cd hx).continuousAt.mul (c _ hx)).1
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_of_nonneg cut_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) cut_le
  · filter_upwards [ae_restrict_mem h.open_D.measurableSet] with x hx
    exact tendsto_const_nhds.congr' ((cut_one hx).mono fun _ e => by simp [e])

end Current

def weight (B : Box) (C : ℝ) (x : X4) :=
  Real.exp (C * ((B.b - B.a) - B.σ * (x 0 - B.start)))

variable {C : ℝ}

theorem weight_cd : ContDiff ℝ 1 (B.weight C) := by unfold weight; fun_prop

theorem weight_pos (B : Box) (C : ℝ) (x : X4) : 0 < B.weight C x := Real.exp_pos _

theorem Valid.weight_mem (h : B.Valid) (hc : 0 ≤ C) {x} (hx : x ∈ B.K) :
    B.weight C x ∈ Icc 1 (Real.exp (C * (B.b - B.a))) := by
  have e : B.σ * (x 0 - B.start) ∈ Icc 0 (B.b - B.a) := by
    obtain ⟨l,r⟩ := hx.1
    rcases h.sign with s|s <;> norm_num [s,start] <;> constructor <;> linarith
  exact ⟨Real.one_le_exp (mul_nonneg hc (sub_nonneg.mpr e.2)),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ e.1) hc)⟩

namespace Current

theorem weighted (h : B.Current J) (C : ℝ) :
    B.Current (fun x => B.weight C x • J x) where
  toValid := h.toValid
  cdJ x hx := weight_cd.contDiffAt.smul (h.cdJ _ hx)
  init x hx xt := by rw [h.init _ hx xt, smul_zero]
  nonneg x hx := mul_nonneg (weight_pos _ _ _).le (h.nonneg _ hx)
  speed x hx := by
    have p := weight_pos B C x
    rw [norm_smul, Real.norm_of_nonneg p.le,Pi.smul_apply,smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (h.speed _ hx) p.le]
  out x hx := by
    rw [map_smul,smul_eq_mul,mul_left_comm]
    exact mul_nonneg (weight_pos ..).le (h.out _ hx)

theorem weighted_div (h : B.Current J) {x} (hx : x ∈ B.K) :
    B.σ * Div (fun y => B.weight C y • J y) x =
      B.weight C x * (B.σ * Div J x - C * J x 0) := by
  rw [Gate.currentDiv_smul
    (weight_cd.differentiable (by decide) x) ((h.cdJ x hx).differentiableAt (by decide))]
  have e : fderiv ℝ (B.weight C) x (J x) =
      B.weight C x * (C * (-(B.σ * J x 0))) := by
    unfold weight
    simp (disch := fun_prop) [fderiv_exp, fderiv_const_mul,
      fderiv_const_sub,fderiv_sub_const,fderiv_apply]
  rw [e]
  rcases h.sign with s|s <;> rw [s] <;> ring

def price (B : Box) (C : ℝ) := √(Real.exp (C * (B.b-B.a)) * C)

theorem estimate {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : X4 → E} {f : X4 → F}
    (h : B.Current J) (hc : 0 ≤ C)
    (hp : ∀ x ∈ B.D, ‖u x‖^2 + B.σ * Div J x ≤ C * (J x 0 + ‖f x‖^2))
    {b} (hf : L2 (volume.restrict B.D) f b) :
    L2 (volume.restrict B.D) u (price B C * b) := by
  obtain ⟨hb,g,ig,ge,cost⟩ := hf
  let a := Real.exp (C * (B.b-B.a)) * C
  have ha : 0 ≤ a := by unfold a; positivity
  let d x := B.σ * Div (fun y => B.weight C y • J y) x
  have hi : IntegrableOn d B.D :=
    integrable fun _ hx =>
      continuousAt_const.mul (div_continuous ((h.weighted C).cdJ _ hx))
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hb, fun x => a * g x - d x,
    (ig.const_mul a).sub hi, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem h.open_D.measurableSet, ge] with x hx gx
    unfold d
    rw [h.weighted_div (small hx), OneTwo.pow_two]
    obtain ⟨w,v⟩ := h.weight_mem hc (small hx)
    have e : B.weight C x * (C * ‖f x‖^2) ≤ a * g x := by
      unfold a
      rw [mul_assoc]
      exact mul_le_mul v (mul_le_mul_of_nonneg_left gx hc) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (hp x hx) (weight_pos B C x).le, e,
      mul_le_mul_of_nonneg_right w (sq_nonneg ‖u x‖)]
  · rw [integral_sub (ig.const_mul _) hi, integral_const_mul,OneTwo.pow_two,mul_pow]
    change _ ≤ √a^2 * b^2
    rw [Real.sq_sqrt ha]
    exact (sub_le_self _ (h.weighted C).green).trans (mul_le_mul_of_nonneg_left cost ha)

end Current

open Gate (GoodWave StressAPI stress)

variable {I : Type} [Fintype I]

local notation "U" => I → ℝ

abbrev flux (a : M4) (j : Jet1 U) : X4 := stress a (fiber U) j

abbrev current (Q : X4 → LC I ℝ) (u : X4 → U) : X4 → X4 :=
  energyCurrent (fun x => (Q x).a) u

structure Proper (B : Box) (Q : X4 → LC I ℝ) : Prop extends B.Valid where
  cdQ : ∀ x ∈ B.K, ContDiffAt ℝ 1 Q x
  good : ∀ x ∈ B.K, GoodWave (Q x).a
  speed : ∀ x ∈ B.K, ∀ j : Jet1 U,
    24 * (B.b - B.a) * ‖flux (Q x).a j‖ ≤ B.r * flux (Q x).a j 0
  out : ∀ x ∈ B.K, ∀ j : Jet1 U, 0 ≤ B.σ * fderiv ℝ B.ρ x (flux (Q x).a j)

structure Test (B : Box) (u : X4 → U) : Prop where
  cd : ∀ x ∈ B.K, ContDiffAt ℝ 2 u x
  init : ∀ x ∈ B.K, x 0 = B.start → j1 u x = 0

variable {Q : X4 → LC I ℝ} {w : X4 → ℝ}

namespace Proper
open Ultra.Extensions
open scoped FilterAll Ultra.Grow

variable [StressAPI]

theorem energy (h : B.Proper Q) {u} (t : B.Test u) : B.Current (current Q u) where
  toValid := h.toValid
  cdJ x hx := energyCurrent_cd (h.cdQ x hx).fst (t.cd _ hx)
  init x hx xt := energyCurrent_zero (t.init x hx xt)
  nonneg x hx := energyCurrent_nonneg (h.good x hx)
  speed x hx := h.speed x hx _
  out x hx := h.out x hx _

theorem point (h : B.Proper Q) (hw : ∀ x ∈ B.K, ContinuousAt w x ∧ w x ≠ 0)
    (x : Hy X4) (hx : Ev (x ∈ B.K)) (u : Hy (X4 → U)) (t : Ev (B.Test u)) :
    ‖u x‖^2 + B.σ * Div (current Q u) x ≲ current Q u x 0 + ‖w x • wc Q u x‖^2 := by
  obtain ⟨y,hy,n⟩ := compact.exists_near hx
  have c := h.cdQ _ hy
  have nearA : Near (𝓝 (Q y).a) (Q x).a :=
    c.fst.continuousAt.tendsto.comp n.tendsto
  have bb : Near (𝓝 (Q y).b) (Q x).b :=
    c.snd.fst.continuousAt.tendsto.comp n.tendsto
  have cc : Near (𝓝 (Q y).c) (Q x).c :=
    c.snd.snd.continuousAt.tendsto.comp n.tendsto
  let A := fun x => (Q x).a
  have da : Near (𝓝 (grad A y)) (grad A x) :=
    (c.fst.grad (k := 0) le_rfl).continuousAt.tendsto.comp n.tendsto
  have e : current Q u x 0 ≐ ‖j1 u x‖ ^ 2 :=
    energyCurrent_coercive (h.good _ hy) nearA
  have p : Ev (0 ≤ current Q u x 0) :=
    filter_all _ => (h.energy ¡t).nonneg _ ¡hx
  have d : Div (current Q u) x ≲ ‖j1 u x‖ * (‖j1 u x‖ + ‖wc Q u x‖) :=
    energyCurrent_wc
      (filter_all _ => (h.cdQ _ ¡hx).fst) (filter_all _ => (¡t).cd _ ¡hx)
      (filter_all _ => h.good _ ¡hx) (limited_of_near nearA)
      (limited_of_near da) (limited_of_near bb) (limited_of_near cc)
  obtain ⟨ct,nz⟩ := hw y hy
  have nw : Near (𝓝 (w y)) (w x) := ct.tendsto.comp n.tendsto
  have l : Ev (‖u x‖ ≤ ‖j1 u x‖) := .of_forall (norm_fst_le (j1 u x))
  simp only [norm_smul, Real.norm_eq_abs]
  have lo : Ev (|w y| / 2 < |w x|) :=
    nw.tendsto.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr nz)))
  ugrow [lo,nz,l,e,p,d]

theorem finite (h : B.Proper Q) (hw : ∀ x ∈ B.K, ContinuousAt w x ∧ w x ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u, B.Test u → ∀ b,
      L2 (volume.restrict B.D) (fun x => w x • wc Q u x) b →
      L2 (volume.restrict B.D) u (A*b) := by
  obtain ⟨C,_,p,e⟩ := Budget.base.uniform
    (fun z : X4 × (X4 → U) => z.1 ∈ B.K ∧ B.Test z.2)
    (fun z => ‖z.2 z.1‖^2 + B.σ * Div (current Q z.2) z.1)
    (fun z => current Q z.2 z.1 0 + ‖w z.1 • wc Q z.2 z.1‖^2)
    (fun z hz => Budget.base.of_bound (h.point hw z.1 (ev_and.mp hz).1 z.2 (ev_and.mp hz).2))
  apply ev_const.mp
  filter_upwards [p,e] with i p e
  refine ⟨Current.price B C, Real.sqrt_nonneg _, fun u t _ g =>
    (h.energy t).estimate p.le (fun x d => ?_) g⟩
  have f := e (x,u) ⟨small d,t⟩
  rw [abs_of_nonneg (add_nonneg ((h.energy t).nonneg x (small d)) (sq_nonneg _))] at f
  exact (le_abs_self _).trans f

theorem zero (h : B.Proper Q) {u} (t : B.Test u)
    (hz : ∀ x ∈ B.D, wc Q u x = 0) : EqOn u 0 B.D := by
  obtain ⟨a,_,e⟩ := h.finite (w := fun _ => 1) (fun _ _ => ⟨continuousAt_const,one_ne_zero⟩)
  have b : L2 (volume.restrict B.D) u 0 := by
    rw [← mul_zero a]
    exact e _ t _ (ball.lzero.lcongr ((ae_restrict_mem h.open_D.measurableSet).mono
      fun _ d => by simp [hz _ d]))
  apply Measure.eqOn_of_ae_eq (μ := volume) _ (fun _ d =>
    (t.cd _ (small d)).continuousAt.continuousWithinAt) continuousOn_const
    (by rw [h.open_D.interior_eq]; exact subset_closure)
  obtain ⟨_,g,i,v,c⟩ := b
  simp only [OneTwo.pow_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at c
  have p := v.mono fun x e => (sq_nonneg ‖u x‖).trans e
  have z := (integral_eq_zero_iff_of_nonneg_ae p i).mp
    (le_antisymm c (integral_nonneg_of_ae p))
  filter_upwards [v,z] with x hx zx
  simpa [zx] using! hx

theorem core_zero (h : B.Proper Q) {u} (t : B.Test u)
    (hz : ∀ x ∈ B.D, wc Q u x = 0)
    {x} (ht : x 0 ∈ Icc B.a B.b) (hx : sp x ∈ Metric.ball B.z (B.r/4))
    (hp : B.ρ x < 0 ∨ (B.ρ x ≤ 0 ∧ 0 < B.σ * pd 0 B.ρ x)) :
    u x = 0 := by
  have k : x ∈ B.K := ⟨ht,Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith [h.pos]) hx)⟩
  by_cases d : x 0 = B.start
  · exact congrArg Prod.fst (t.init x k d)
  let v : X4 := (-B.σ) • (Pi.single 0 1 : X4)
  let y (r : ℝ) := x + r • v
  have dy : HasDerivAt y v 0 := by
    simpa [y] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have y0 : y 0 = x := by simp [y]
  have l : Tendsto y (𝓝[>] 0) (𝓝 x) :=
    y0 ▸ dy.continuousAt.continuousWithinAt
  have p : ∀ᶠ r in 𝓝[>] 0, B.ρ (y r) < 0 := by
    rcases hp with hp | ⟨hp,dp⟩
    · exact ((h.cd x k).continuousAt.tendsto.comp l).eventually (gt_mem_nhds hp)
    · have e : HasDerivAt (B.ρ ∘ y) (fderiv ℝ B.ρ x v) 0 :=
        HasFDerivAt.comp_hasDerivAt _ (by
          rw [y0]
          exact ((h.cd _ k).differentiableAt (by decide)).hasFDerivAt) dy
      have n : fderiv ℝ B.ρ x v < 0 := by simpa [v,pd] using dp
      have e' := (e.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds n)
      filter_upwards [self_mem_nhdsWithin,e'] with r r0 er
      change 0 < r at r0
      simp only [Function.comp_apply,zero_add,y0,smul_eq_mul] at er
      nlinarith [inv_pos.mpr r0]
  have a : ∀ᶠ r in 𝓝[>] 0, y r 0 ∈ Ioo B.a B.b := by
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr d))] with r hr
    simp only [y,v,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    obtain ⟨l,r'⟩ := hr
    obtain ⟨e,f⟩ := ht
    rcases h.sign with s|s
    · simp [start,s,abs_of_nonneg (sub_nonneg.mpr e)] at r'
      rw [s]; constructor <;> linarith
    · norm_num [start,s,abs_of_nonpos (sub_nonpos.mpr f)] at r'
      rw [s]; constructor <;> linarith
  apply tendsto_nhds_unique ((t.cd _ k).continuousAt.tendsto.comp l)
  apply tendsto_const_nhds.congr'
  have z : ∀ᶠ r in 𝓝[>] 0, sp (y r) ∈ Metric.ball B.z (B.r/4) :=
    ((continuous_sp.tendsto x).comp l) (Metric.isOpen_ball.mem_nhds hx)
  filter_upwards [a,z,p] with r a z p
  exact (h.zero t hz (h.core a z p)).symm

end Proper

section

variable {p : X4} {a : M4}

/-- Strict flux at the limiting metric. -/
def Strict (I : Type) [Fintype I] (a : M4) (p : X4) : Prop :=
  ∀ j : Jet1 (I → ℝ), j ≠ 0 → 0 < p ⬝ᵥ flux a j

theorem Strict.time [StressAPI] (hg : GoodWave a) :
    Strict I a (Pi.single 0 1) := by
  intro j hj
  simpa using (StressAPI.positive hg fiber_pos hj)

theorem Strict.temporal [StressAPI] (hg : GoodWave a)
    (hp : (Gate.waveCone a).temporal p) : Strict I a p := by
  intro j hj
  refine hp _ (StressAPI.causal hg fiber_pos j) (fun e => ?_)
  exact (StressAPI.positive hg fiber_pos hj).ne' (congrFun e _)

theorem Strict.open (hp : Strict I a p) :
    ∀ᶠ z : M4 × X4 × ℝ in 𝓝 (a,p,0), ∀ j : Jet1 U,
      z.2.2 * ‖flux z.1 j‖ ≤ z.2.1 ⬝ᵥ flux z.1 j := by
  let R := {z : (M4 × X4 × ℝ) × Jet1 U |
    z.1.2.2 * ‖flux z.1.1 z.2‖ < z.1.2.1 ⬝ᵥ flux z.1.1 z.2}
  have c : Continuous (fun z : (M4 × X4 × ℝ) × Jet1 U => flux z.1.1 z.2) :=
    Gate.continuous_stress continuous_fst.fst continuous_const continuous_snd
  have g : IsOpen R := isOpen_lt (continuous_fst.snd.snd.mul c.norm)
    (continuous_fst.snd.fst.dotProduct c)
  have d : {(a,p,(0 : ℝ))} ×ˢ Metric.sphere 0 1 ⊆ R := by
    rintro ⟨_,j⟩ ⟨rfl,hj⟩
    simpa [R] using hp j (by rintro rfl; simp at hj)
  obtain ⟨u,v,ou,_,e,b,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere ..) g d
  filter_upwards [ou.mem_nhds (e rfl)] with z hz j
  by_cases n : j = 0
  · have f : flux z.1 j = 0 := by
      simpa [n] using Gate.stress_smul z.1 (fiber U) 0 j
    simp [f]
  have j' := h (a := (z,‖j‖⁻¹ • j)) ⟨hz,b (by simp [norm_smul,n])⟩
  unfold R flux at j'
  simp only [mem_ofPred_eq, Gate.stress_smul,norm_smul,dotProduct_smul] at j'
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_left_comm] at j'
  exact (lt_of_mul_lt_mul_left j' (sq_nonneg _)).le

theorem speed_margin [StressAPI] (I : Type) [Fintype I] (hg : GoodWave a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in 𝓝 a,
      ∀ j : Jet1 (I → ℝ), c * ‖flux m j‖ ≤ flux m j 0 := by
  obtain ⟨ε,e,h⟩ := Metric.eventually_nhds_iff.mp (Strict.time (I := I) hg).open
  refine ⟨ε/2, by positivity, Metric.eventually_nhds_iff.mpr ⟨ε,e,?_⟩⟩
  intro m hm
  have g : dist (m, Pi.single 0 1, ε/2) (a, (Pi.single 0 1 : X4), 0) < ε := by
    simp [Prod.dist_eq,e,hm,abs_of_pos e]
  simpa using h g

theorem Strict.persists (hp : Strict I a p)
    {m : Hy M4} {q : Hy X4} (nm : Near (𝓝 a) m) (nq : Near (𝓝 p) q) :
    Ev (∀ j : Jet1 U, 0 ≤ q ⬝ᵥ flux m j) := by
  simpa only [zero_mul] using! (nm.tendsto.prodMk_nhds
    (nq.tendsto.prodMk_nhds tendsto_const_nhds)).eventually hp.open

theorem proper_margin [StressAPI] (hg : GoodWave a) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : Hy Box, ∀ Q : Hy (X4 → LC I ℝ), Ev B.Valid →
      Ev (B.b - B.a ≤ η * B.r) →
      (∀ x : Hy X4, Ev (x ∈ B.K) →
        Ev (ContDiffAt ℝ 1 Q x) ∧ Ev ((Q x).a.IsSymm) ∧ Near (𝓝 a) (Q x).a ∧
        (Ev (grad B.ρ x = 0) ∨
          ∃ p : X4, Strict I a p ∧ Near (𝓝 p) (B.σ • grad B.ρ x))) →
      Ev (B.Proper Q) := by
  obtain ⟨c,pc,e⟩ := speed_margin I hg
  refine ⟨c/24, by positivity, ?_⟩
  intro B Q v l asc
  have g : Ev (∀ x ∈ B.K,
      ContDiffAt ℝ 1 Q x ∧ GoodWave (Q x).a ∧
      ∀ j : Jet1 U,
        c * ‖flux (Q x).a j‖ ≤ flux (Q x).a j 0 ∧
        0 ≤ (B.σ • grad B.ρ x) ⬝ᵥ flux (Q x).a j) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨cd,s,m,d⟩ := asc x hx
    refine ev_and.mpr ⟨cd, ev_and.mpr ⟨goodWave_near hg m s, ?_⟩⟩
    have dr : Ev (∀ j : Jet1 U, 0 ≤ (B.σ • grad B.ρ x) ⬝ᵥ flux (Q x).a j) := by
      rcases d with z|⟨p,t,nq⟩
      · exact z.mono fun z _ => by simp [z]
      · exact t.persists m nq
    filter_upwards [dr,m.tendsto.eventually e] with i dr y j
    exact ⟨y j,dr j⟩
  filter_upwards [v,l,g] with i v l g
  exact {
    toValid := v
    cdQ := fun _ hx => (g _ hx).1
    good := fun _ hx => (g _ hx).2.1
    out := fun _ hx j => by
      simpa only [smul_dotProduct,grad_dot,smul_eq_mul] using ((g _ hx).2.2 j).2
    speed := fun x hx j => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((g x hx).2.2 j).1 v.pos.le)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  }

end
end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core
