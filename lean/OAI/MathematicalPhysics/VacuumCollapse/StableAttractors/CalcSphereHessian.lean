module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

/-!
# Trace-free Hessian on sphere patches

Mixed orthogonal components of the ambient Hessian in tangent
directions are independent of extension from the sphere. If they
vanish on a patch in dimension ≥ 2, the function there is locally
affine (restriction from ambient).

Proof:

* For f on the sphere define its flat representative
  `chart b f y = weight y * f (unstereo b y)`, using a stereographic
  chart; `weight` is the inverse conformal factor, a simple quadratic.
  `chart_mixed` is a conformal covariance formula: in an orthogonal
  direction pair, derivative of weight cancels the second-order chart
  correction. Orthogonality of the pair is preserved by the chart, so
  pure-trace Hessian translates to pure-trace Hessian for this
  representative. And since it depends only on sphere values,
  this also gives intrinsicness (`shell_hessian_congr`).
* `StereoHess.euclidean`: in flat coordinates the pure-trace condition
  forces Hessian locally constant by commuting three partials
  (needs two or more dimensions). Integrating back, the function is
  locally affine plus multiple of `weight`. This is just what we
  need for `shell_affine_of_hessian`, by the stereographic formulas.

Higher regularity here suffices for our applications (we assume
ambient C² at a point, or C³ there for rigidity).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Filter Topology ContinuousLinearMap

variable {d : ℕ}

/-! ## A conformal formula -/

namespace StereoHess
open Extensions

/-- Inverse stereo factor. -/
def weight (x : X d) := (1/2 : ℝ) * (1 + len x ^ 2)

lemma weight_pos (x : X d) : 0 < weight x := by unfold weight; positivity

lemma weight_mul (x : X d) : weight x * stereoFac x = 1 := by
  rw [weight, mul_assoc, mul_comm _ (stereoFac x), stereoFac_mul]
  norm_num

lemma weight_smooth {k : WithTop ℕ∞} : ContDiff ℝ k (weight : X d → ℝ) :=
  contDiff_const.mul (contDiff_const.add contDiff_len_sq)

lemma weight_diff (x : X d) : DifferentiableAt ℝ weight x :=
  (weight_smooth (k := 1)).differentiable (by trivial) _

lemma weight_deriv (x v : X d) : fderiv ℝ weight x v = x ⬝ᵥ v := by
  change fderiv ℝ ((1/2 : ℝ) • (fun y => 1 + len y ^ 2)) x v = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_const_add, smul_apply,
    fderiv_len_sq, smul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul]

variable {x v w : X d} (b : Bool)

-- Weighted derivative of unstereo, in a form making `chart_mixed` simple.

private def tang (b : Bool) (w x : X d) : X (d+1) :=
  X.cons 0 w - (x ⬝ᵥ w) • (unstereo b x - stereoPole b)

private lemma tang_eq (w x : X d) :
    tang b w x = weight x • fderiv ℝ (unstereo b) x w := by
  rw [tang, unstereo_pole, add_sub_cancel_left, fderiv_unstereo, smul_sub,
    smul_smul, smul_smul, weight_mul, one_smul, smul_smul, ← mul_assoc,
    pow_two, ← mul_assoc (weight x), weight_mul, one_mul, mul_comm (stereoFac x)]

/-- Weighted chart representative. -/
def chart (f : X (d+1) → ℝ) (x : X d) := weight x * f (unstereo b x)

variable {f : X (d+1) → ℝ}

lemma chart_reg {k : ℕ∞} (hf : CAt k f (unstereo b x)) : CAt k (chart b f) x :=
  weight_smooth.contDiffAt.mul (hf.chain (contDiff_unstereo b).contDiffAt)

private lemma chart_deriv (hf : DifferentiableAt ℝ f (unstereo b x)) (w : X d) :
    fderiv ℝ (chart b f) x w =
      fderiv ℝ f (unstereo b x) (tang b w x) + f (unstereo b x) * (x ⬝ᵥ w) := by
  have hc : DifferentiableAt ℝ (fun y => f (unstereo b y)) x :=
    hf.comp x (differentiable_unstereo b x)
  unfold chart
  rw [fderiv_fun_mul (weight_diff x) hc, add_apply, smul_apply, smul_apply,
    weight_deriv, fderiv_chain hf (differentiable_unstereo b x),
    tang_eq, map_smul, smul_eq_mul, smul_eq_mul]

lemma chart_mixed (h : v ⬝ᵥ w = 0) (hf : CAt 2 f (unstereo b x)) :
    fderiv ℝ (fderiv ℝ (chart b f)) x v w =
      weight x * fderiv ℝ (fderiv ℝ f) (unstereo b x)
        (fderiv ℝ (unstereo b) x v) (fderiv ℝ (unstereo b) x w) := by
  let y (t : ℝ) := x + t • v
  have y0 : y 0 = x := by simp [y]
  let z t := unstereo b (y t)
  have z0 : z 0 = unstereo b x := congrArg (unstereo b) y0
  have dz : HasDerivAt z (fderiv ℝ (unstereo b) x v) 0 :=
    (differentiable_unstereo b x).along_line v
  have e (t) : y t ⬝ᵥ w = x ⬝ᵥ w := by
    rw [add_dotProduct, smul_dotProduct, h, smul_zero, add_zero]
  -- Along y, differentiate the identity for the w-component.
  have eq : (fun t => fderiv ℝ (chart b f) (y t) w) =ᶠ[𝓝 0]
      fun t => fderiv ℝ f (z t) (tang b w (y t)) + f (z t) * (x ⬝ᵥ w) := by
    have tz : Tendsto z (𝓝 0) (𝓝 (unstereo b x)) := z0 ▸ dz.continuousAt
    filter_upwards [tz.eventually (hf.ev (by decide))] with t ht
    rw [chart_deriv b (x := y t) (ht.diff (by decide)), e]
  have dt : HasDerivAt (fun t => tang b w (y t))
      (-((x ⬝ᵥ w) • fderiv ℝ (unstereo b) x v)) 0 := by
    simp only [tang, e]
    exact ((dz.sub_const _).const_smul (x ⬝ᵥ w)).const_sub _
  have d₂ := (((hf.fderiv_c le_rfl).diff1.along_path dz z0).clm_apply dt).add
    (((hf.diff (by decide)).along_path dz z0).mul_const (x ⬝ᵥ w))
  rw [y0, z0, tang_eq, map_smul, map_neg, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm (x ⬝ᵥ w), neg_add_cancel_right] at d₂
  have d₁ := ((chart_reg b hf).fderiv_c le_rfl).diff1.along_line v
  exact ((apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 d₁).unique (d₂.congr_of_eventuallyEq eq)

lemma unstereo_limit (y : X d) :
    Tendsto (unstereo b) (𝓝 y) (𝓝[shell (d+1)] (unstereo b y)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_unstereo b).continuousAt, .of_forall fun _ => (unstereo_mem _ _).1⟩

end StereoHess

open StereoHess

/-- Trace-free Hessian components are intrinsic. -/
theorem shell_hessian_congr {x v w : X (d+1)} (hx : x ∈ shell (d+1))
    {f g : X (d+1) → ℝ} (hf : CAt 2 f x) (hg : CAt 2 g x)
    (he : f =ᶠ[𝓝[shell (d+1)] x] g)
    (hv : x ⬝ᵥ v = 0) (hw : x ⬝ᵥ w = 0) (h : v ⬝ᵥ w = 0) :
    iteratedFDeriv ℝ 2 f x ![v, w] = iteratedFDeriv ℝ 2 g x ![v, w] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨b, hx⟩ : ∃ b, x ∈ stereoDom b := ⟨_, stereoBest_mem hx⟩
  let y := stereo b x
  let p := fderiv ℝ (stereo b) x v
  let q := fderiv ℝ (stereo b) x w
  have hy : unstereo b y = x := unstereo_stereo hx
  have hp : fderiv ℝ (unstereo b) y p = v := fderiv_unstereo_stereo hx hv
  have hq : fderiv ℝ (unstereo b) y q = w := fderiv_unstereo_stereo hx hw
  have hpq : p ⬝ᵥ q = 0 := by
    have h' := dot_fderiv_unstereo b y p q
    rw [hp, hq, h] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left (pow_ne_zero _ (stereoFac_pos _).ne')
  rw [← hy] at he hf hg
  have he' : chart b f =ᶠ[𝓝 y] chart b g :=
    (he.comp_tendsto (unstereo_limit b y)).mono fun _ eq => congrArg (weight _ * ·) eq
  apply mul_left_cancel₀ (weight_pos y).ne'
  rw [← hp, ← hq, ← hy, ← chart_mixed b hpq hf, ← chart_mixed b hpq hg, he'.fderiv.fderiv_eq]

/-! ## Euclidean rigidity -/

lemma eventuallyEq_of_pd_eq {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] [Finite ι]
    {x : E} {f g : E → F} (hf : CAt 1 f x) (hg : CAt 1 g x)
    (hx : f x = g x) (hp : ∀ i : ι, pd i f =ᶠ[𝓝 x] pd i g) :
    f =ᶠ[𝓝 x] g := by
  let := Fintype.ofFinite ι
  have he := (hf.ev (by decide)).and ((hg.ev (by decide)).and
    (eventually_all.mpr (show ∀ i, ∀ᶠ y in 𝓝 x, pd i f y = pd i g y from hp)))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp he
  have he' : Set.EqOn f g (Metric.ball x r) := by
    refine Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ) (convex_ball x r).isPreconnected
      (fun _ hy => (h hy).1.diff1.differentiableWithinAt)
      (fun _ hy => (h hy).2.1.diff1.differentiableWithinAt)
      (fun y hy => ?_) (Metric.mem_ball_self hr) hx
    ext v
    rw [fderiv_eq_sum, fderiv_eq_sum]
    simp only [(h hy).2.2]
  exact mem_of_superset (Metric.ball_mem_nhds x hr) (fun _ hy => he' hy)

namespace StereoHess

variable {x : X d} {f : X d → ℝ}

private lemma isotropic_at (hf : CAt 2 f x)
    (h : ∀ v w, v ⬝ᵥ w = 0 → fderiv ℝ (fderiv ℝ f) x v w = 0) :
    (∀ i j, i ≠ j → pd i (pd j f) x = 0) ∧
      (∀ i j, pd i (pd i f) x = pd j (pd j f) x) := by
  have e (i j) : pd i (pd j f) x =
      fderiv ℝ (fderiv ℝ f) x (axis _ i) (axis _ j) :=
    fderiv_eval_const (hf.fderiv_c le_rfl).diff1 _ _
  simp only [e]
  have m (i j) (hij : i ≠ j) : fderiv ℝ (fderiv ℝ f) x (axis _ i) (axis _ j) = 0 :=
    h _ _ (by rw [axis_dot, axis_apply, ite_eq_right hij])
  refine ⟨m, fun i j => ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · rfl
  have p := h (axis _ i + axis _ j) (axis _ i - axis _ j)
    (by simp [add_dotProduct, dotProduct_sub, hij, Ne.symm hij])
  rw [map_add, add_apply, map_sub, map_sub, m _ _ hij, m _ _ (Ne.symm hij)] at p
  simpa only [sub_zero, zero_sub, ← sub_eq_add_neg, sub_eq_zero] using p

lemma euclidean (hd : 2 ≤ d) (hf : CAt 3 f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, v ⬝ᵥ w = 0 → fderiv ℝ (fderiv ℝ f) y v w = 0) :
    ∃ (A C : ℝ) (B : X d), f =ᶠ[𝓝 x] fun y => A + C * weight y + B ⬝ᵥ y := by
  have h₃ := hf.ev (by decide)
  have he := (h₃.and h).mono fun y h => isotropic_at (h.1.lower (by decide)) h.2
  let := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin d))
  let C := pd i₀ (pd i₀ f) x
  have diag (i) : pd i (pd i f) =ᶠ[𝓝 x] (fun _ => C) := by
    refine eventuallyEq_of_pd_eq ((hf.pd i le_rfl).pd i le_rfl) (CAt.const _)
      (he.self_of_nhds.2 i i₀) (fun j => ?_)
    obtain ⟨k, hk⟩ := exists_ne j
    filter_upwards [h₃, he.eventually_nhds] with y hy hey
    have e₁ : pd i (pd i f) =ᶠ[𝓝 y] pd k (pd k f) := hey.mono fun _ hz => hz.2 i k
    have e₂ : pd j (pd k f) =ᶠ[𝓝 y] fun _ => 0 := hey.mono fun _ hz => hz.1 j k hk.symm
    rw [pd_congr j e₁, pd_comm _ _ (hy.pd _ le_rfl), pd_congr k e₂, pd_const, pd_const]
  let B : X d := fun i => pd i f x - C * x i
  have grad (i) : pd i f =ᶠ[𝓝 x] fun y => C * y i + B i := by
    refine eventuallyEq_of_pd_eq (hf.pd i (by decide)) (by unfold CAt; fun_prop)
      (add_sub_cancel ..).symm (fun j => ?_)
    filter_upwards [he, diag i] with y hy hi
    refine Eq.trans ?_ (pd_of j (((hasFDerivAt_apply i y).const_mul C).add_const (B i))).symm
    change _ = C * (axis (X d) j i)
    rw [axis_apply]
    obtain rfl | hij := eq_or_ne i j
    · simp [hi]
    · simp [hij, hy.1 j i (Ne.symm hij)]
  let A := f x - B ⬝ᵥ x - C * weight x
  refine ⟨A, C, B, eventuallyEq_of_pd_eq (hf.lower (by decide)) ?_
    (by rw [sub_add_cancel, sub_add_cancel]) (fun i => ?_)⟩
  · exact ((CAt.const A).add ((CAt.const C).mul weight_smooth.contDiffAt)).add
      (by fun_prop)
  filter_upwards [grad i] with y hy
  refine Eq.trans ?_ (pd_of i ((((weight_diff y).hasFDerivAt.const_mul C).const_add A).add
    (dotCLM _ B).hasFDerivAt)).symm
  change _ = C * fderiv ℝ weight y (axis _ i) + B ⬝ᵥ axis _ i
  rw [hy, weight_deriv, dot_axis, dot_axis]

end StereoHess

/-- Local pure-trace Hessian condition forces local restriction
of an affine function, for intrinsic sphere dimension ≥ 2. -/
theorem shell_affine_of_hessian (hd : 2 ≤ d)
    {x : X (d+1)} (hx : x ∈ shell (d+1))
    {f : X (d+1) → ℝ} (hf : CAt 3 f x)
    (h : ∀ᶠ y in 𝓝[shell (d+1)] x, ∀ v w,
      y ⬝ᵥ v = 0 → y ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 →
      iteratedFDeriv ℝ 2 f y ![v, w] = 0) :
    ∃ (a : ℝ) (b : X (d+1)), f =ᶠ[𝓝[shell (d+1)] x] (fun y => a + b ⬝ᵥ y) := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨b, hx⟩ : ∃ b, x ∈ stereoDom b := ⟨_, stereoBest_mem hx⟩
  rw [← unstereo_stereo hx] at hf h
  have he : ∀ᶠ y in 𝓝 (stereo b x), ∀ v w, v ⬝ᵥ w = 0 →
      fderiv ℝ (fderiv ℝ (chart b f)) y v w = 0 := by
    filter_upwards [(unstereo_limit _ _).eventually h,
      (continuous_unstereo b).continuousAt.eventually (hf.ev (by decide))]
      with y hy hf v w hvw
    rw [chart_mixed b hvw (hf.lower (by decide)), hy, mul_zero]
    · exact fderiv_unstereo_tan ..
    · exact fderiv_unstereo_tan ..
    · rw [dot_fderiv_unstereo, hvw, mul_zero]
  obtain ⟨A, C, B, eq⟩ := euclidean hd (chart_reg _ hf) he
  refine ⟨A + C, X.cons (-A * poleSign b) B, ?_⟩
  filter_upwards [stereoDom_mem_nhds hx,
    mem_nhdsWithin_of_mem_nhds ((continuousAt_stereo hx).eventually eq)] with y hy e
  rw [chart, unstereo_stereo hy] at e
  have fac := stereoFac_stereo hy
  have tail := unstereo_tail b (stereo b y)
  rw [unstereo_stereo hy] at tail
  rw [X.dot_tail, X.cons_zero, X.tail_cons, tail, dotProduct_smul, smul_eq_mul]
  linear_combination stereoFac (stereo b y) * e -
    (f y - C) * weight_mul (stereo b y) + A * fac

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
