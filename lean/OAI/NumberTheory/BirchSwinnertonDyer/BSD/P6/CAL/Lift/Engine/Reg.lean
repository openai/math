module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Cap
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of the regularized integral
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

variable {f h : ℍ → ℂ} {c : ℂ}

open Metric in
private theorem trunc_holo {s : Set ℂ} (ho : IsOpen s) {F : ℂ → ℍ → ℂ}
    (ha : ∀ z, DifferentiableOn ℂ (fun x => F x z) s)
    (hc : ∀ x ∈ s, Continuous (F x)) {T C : ℝ}
    (hb : ∀ x ∈ s, ∀ z ∈ islands T, ‖F x z‖ ≤ C) :
    DifferentiableOn ℂ (fun x => trunc T (F x)) s := by
  classical
  let D (x z) := deriv (fun w => F w z) x
  have d x (hx : x ∈ s) z : HasDerivAt (fun w => F w z) (D x z) x :=
    ((ha z).differentiableAt (ho.mem_nhds hx)).hasDerivAt
  intro x hx
  have m : Measurable (D x) := by
    let a w := if w ∈ s then w else x
    have t : Tendsto a (𝓝[≠] x) (𝓝[≠] x) := by
      apply tendsto_id.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
      simp [a,hy]
    refine measurable_of_tendsto_metrizable' (f :=
      fun y z => slope (fun w => F w z) x (a y)) (𝓝[≠] x) (fun y => ?_) ?_
    · have h : a y ∈ s := by unfold a; split <;> assumption
      simp only [slope_def_field]
      exact (((hc _ h).sub (hc _ hx)).div_const _).measurable
    · exact tendsto_pi_nhds.mpr (fun z => (d _ hx z).tendsto_slope.comp t)

  obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp ho x hx
  have h' := half_pos hr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    (ball_mem_nhds x h') ?_ (in_bucket (hc x hx) T) m.aestronglyMeasurable
    ?_ (integrable_const (C/(r/2))) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hc y hy).aestronglyMeasurable
  · filter_upwards [ae_islands T] with z hz y hy
    have k : closedBall y (r/2) ⊆ s :=
      (closedBall_subset_ball' (by linarith [mem_ball.mp hy])).trans b
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h'
      ((ha z).diffContOnCl_ball k)
      (fun w hw => hb w (k (sphere_subset_closedBall hw)) z hz)
  · exact Eventually.of_forall (fun z y hy =>
      d _ (b (ball_subset_ball (half_le_self hr.le) hy)) z)

theorem reg_analytic (hs : Shadow c f h) {s : Set ℂ} (ho : IsOpen s)
    (P : ℂ → ℍ → ℂ)
    (hp : Safe (fun w : s => P w))
    (ha : ∀ z, AnalyticOnNhd ℂ (fun w => P w z) s) :
    AnalyticOnNhd ℂ (fun w => reg (fun z => h z * P w z)) s := by
  refine ((uniform_reg hs hp).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun T => ?_)) ho).analyticOnNhd ho

  obtain ⟨C,H⟩ := soft_weight hp.toSoft hs.continuous (islands_compact T)
  exact trunc_holo ho (fun z => (differentiableOn_const _).mul (ha z).differentiableOn)
    (fun w hw => hs.continuous.mul (hp.continuous ⟨w,hw⟩)) (fun w hw => H ⟨w,hw⟩)

/-! ## Real differentiation -/

variable {P D B : ℍ → ℍ → ℂ} {s : Set ℍ} {v : ℍ}

def chord (h : ℍ → ℂ) (P : ℍ → ℍ → ℂ) (v : ℍ) : ℂ :=
  reg (fun z => h z * P v z)

private theorem writes_trunc (hh : Continuous h) (hv : s ∈ 𝓝 v)
    (hp : Soft (fun w : s => P w))
    (hd : Soft (fun w : s => D w))
    (hb : Soft (fun w : s => B w))
    (hw : ∀ w z, Writes (fun x => P x z) w (D w z) (B w z)) (T : ℝ) :
    Writes (fun x => trunc T (fun z => h z * P x z)) v
      (trunc T (fun z => h z * D v z)) (trunc T (fun z => h z * B v z)) := by
  obtain ⟨A,a⟩ := soft_weight hd hh (islands_compact T)
  obtain ⟨C,b⟩ := soft_weight hb hh (islands_compact T)
  have hs := isOpenEmbedding_coe.isOpenMap.image_mem_nhds hv
  have ct w (h : w ∈ s) : Continuous (P w) := hp.continuous ⟨w,h⟩
  have vs := mem_of_mem_nhds hv
  have cd : Continuous (D v) := hd.continuous ⟨_,vs⟩
  have cb : Continuous (B v) := hb.continuous ⟨_,vs⟩
  have i := in_bucket (hh.fun_mul cd) T
  have j := in_bucket (hh.fun_mul cb) T
  rw [Writes,trunc,trunc, ← integral_pair i j,
    ← stroke.integral_comp_comm (i.prodMk j)]

  conv => arg 2; rw [← ofComplex_apply v]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w z => h z * P (ofComplex w) z)
    (F' := fun w z => stroke (h z * D (ofComplex w) z,h z * B (ofComplex w) z))
    hs ?_ ?_ ?_ ?_ (integrable_const (‖stroke‖ * max A C)) ?_
  · filter_upwards [hs] with w hw'
    obtain ⟨x,hx,rfl⟩ := hw'
    rw [ofComplex_apply]
    exact (hh.mul (ct x hx)).aestronglyMeasurable
  · rw [ofComplex_apply]
    exact in_bucket (hh.mul (ct v vs)) T
  · rw [ofComplex_apply]
    exact (stroke.continuous.comp ((hh.mul cd).prodMk (hh.mul cb))).aestronglyMeasurable
  · filter_upwards [ae_islands T] with z hz w hw'
    obtain ⟨x,hx,rfl⟩ := hw'
    rw [ofComplex_apply]
    refine (stroke.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le_max (a ⟨x,hx⟩ z hz) (b ⟨x,hx⟩ z hz)
  · refine Eventually.of_forall (fun z w hw' => ?_)
    obtain ⟨x,hx,rfl⟩ := hw'
    rw [ofComplex_apply]
    exact ((hw x z).const_mul (h z)).has

theorem writes_chord (hs : Shadow c f h) (hv : s ∈ 𝓝 v)
    (hp : Safe (fun w : s => P w))
    (hd : Safe (fun w : s => D w))
    (hb : Safe (fun w : s => B w))
    (hw : ∀ w z, Writes (fun x => P x z) w (D w z) (B w z)) :
    Writes (chord h P) v (chord h D v) (chord h B v) :=
  Writes.limit (interior_mem_nhds.mpr hv)
    (fun T _ hw' => writes_trunc hs.continuous (mem_interior_iff_mem_nhds.mp hw')
      hp.toSoft hd.toSoft hb.toSoft hw T)
    ((uniform_reg hs hp).mono interior_subset)
    ((uniform_reg hs hd).mono interior_subset)
    ((uniform_reg hs hb).mono interior_subset)

/-! ## Adjointness -/

variable {F G U : ℍ → ℂ}

private theorem stokes_limit (hd : Low F G) (hi : Invariant grp 2 F) {C : ℝ}
    (hb : ∀ t : ℝ, 1 ≤ t → ‖band t (chorus 2 F)‖ ≤ C/t) :
    Tendsto (fun T => trunc T G) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => C/t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [stokes hd hi ht]
  exact hb t ht

theorem trunc_smul (T : ℝ) (a : ℂ) (F : ℍ → ℂ) :
    trunc T (fun z => a * F z) = a * trunc T F :=
  integral_const_mul ..

theorem shadow_stokes (hs : Shadow c f h)
    (hf : Continuous f)
    (hd : Low F G)
    (hi : Invariant grp 2 F)
    (hF : Safe (fun _ : Unit => F)) :
    Tendsto (fun T => trunc T (fun z => h z * G z) +
      c * trunc T (fun z => (z.im : ℂ)^2 * F z * conj (f z))) atTop (𝓝 0) := by
  let L z := (z.im : ℂ)^2 * F z * conj (f z)
  obtain ⟨C,-,b⟩ := pp_quiet hs hF 2
  have k : Low (fun z => h z * F z) (fun z => h z * G z + c * L z) := by
    refine (hs.draws.mul hd).adjust (fun z => ?_)
    unfold L
    rw [add_div, ← mul_div_assoc, add_comm]
    congr 1
    rw [eq_div_iff (pow_ne_zero _ (im_c_ne z))]
    ring
  refine (stokes_limit k (hs.invariant.mul hi) (b ())).congr (fun T => ?_)
  have cf := hd.continuous
  have ct : Continuous (fun z => c * L z) := by unfold L; fun_prop
  rw [trunc_add (hs.continuous.fun_mul hd.down) ct,trunc_smul]

theorem swift_cusp (hf : IsCuspForm grp 2 f) (γ : SL(2,ℤ)) :
    Swift (f ∣[(2:ℤ)] γ) := by
  obtain ⟨n,hn,h⟩ := hf.invariant.exists_period_slash γ
  refine ⟨2*π/n,by positivity,?_⟩
  have k := (hf.vanishing γ).exp_decay_atImInfty (by positivity : 0 < (n : ℝ))
    h.periodic (hf.controlled.slash 2 (γ.mapGL ℝ)).holo (hf.form.bounded γ)
  have e (x : ℝ) : -(2*π/n)*x = -2 * π * x / n := by ring
  simp only [e]
  exact k

theorem trunc_conj (T : ℝ) (F : ℍ → ℂ) :
    trunc T (fun z => conj (F z)) = conj (trunc T F) :=
  integral_conj

variable {V : ℍ → ℂ}

theorem cusp_stokes (hf : IsCuspForm grp 2 f) (hd : Drawn U F V)
    (hi : Invariant grp 0 U) (hu : Soft (fun _ : Unit => U)) :
    Tendsto (fun T => trunc T (fun z => (z.im : ℂ)^2 * F z * conj (f z))) atTop (𝓝 0) := by
  have p : Soft (fun _ : Unit => fun z => conj (U z)) := by
    refine ⟨fun _ => hd.continuous.star,?_⟩
    simpa using hu.growth
  have swift0 : Swift (fun z => f z - 0) := by
    simpa using swift_cusp hf 1
  obtain ⟨C,-,b⟩ := cap_error p hf.controlled.holo.continuous continuous_const
    swift0 2 (fun γ _ => swift_cusp hf γ) 2
  specialize b ()
  have e t : band t (fun _ => 0) = 0 := by simp [band]
  simp only [zero_mul,e,sub_zero] at b
  let L z := (z.im : ℂ)^2 * F z * conj (f z)
  have k : Low (fun z => f z * conj (U z)) (fun z => conj (L z)) := by
    refine ((Draws.hol hf.controlled.holo).mul hd.cnj.draws).adjust (fun z => ?_)
    unfold L
    rw [eq_div_iff (pow_ne_zero _ (im_c_ne z))]
    simp; ring

  have ii' : Invariant grp 0 (fun z => conj (U z)) := by
    rw [invariant_zero_iff] at hi ⊢
    intro γ hγ z
    rw [hi _ hγ z]
  simpa [trunc_conj] using (stokes_limit k (hf.invariant.mul ii') b).star

theorem up_invariant (hd : Drawn U F V) (hi : Invariant grp 0 U) :
    Invariant grp 2 F := by
  rw [invariant_zero_iff] at hi
  intro γ hγ
  funext z
  have k := (hd.writes _).pre _ (smul_deriv γ z)
  rw [funext (hi _ hγ)] at k
  rw [slash_two,mul_comm]
  exact (k.unique (hd.writes z)).1

theorem transfer (hs : Shadow c f h) (hf : IsCuspForm grp 2 f)
    (hd : Drawn U F V) (hi : Invariant grp 0 U)
    (hu : Soft (fun _ : Unit => U))
    (hl : Low F G) (hp : Safe (fun _ : Unit => F)) :
    Tendsto (fun T => trunc T (fun z => h z * G z)) atTop (𝓝 0) := by
  have k := shadow_stokes hs hf.controlled.holo.continuous hl (up_invariant hd hi) hp
  simpa using k.sub ((cusp_stokes hf hd hi hu).const_mul c)

theorem reg_eq_zero_of_scaled {a : ℂ} (ha : a ≠ 0)
    (k : Tendsto (fun T => trunc T (fun z => h z * (a * G z))) atTop (𝓝 0)) :
    reg (fun z => h z * G z) = 0 := by
  simp only [mul_left_comm (h _) a,trunc_smul] at k
  have l := k.const_mul a⁻¹
  simp only [inv_mul_cancel_left₀ ha,mul_zero] at l
  exact l.limUnder_eq

theorem reg_scale (a : ℂ)
    (k : Tendsto (fun T => trunc T (fun z => h z * G z)) atTop
      (𝓝 (reg (fun z => h z * G z)))) :
    reg (fun z => h z * (a * G z)) = a * reg (fun z => h z * G z) := by
  unfold reg
  simp only [mul_left_comm (h _) a,trunc_smul]
  exact (k.const_mul a).limUnder_eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
