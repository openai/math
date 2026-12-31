module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.SpecAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Banded signal calculus

We prove the estimates of SpecAPI. We start by assuming the estimates on
masks and kernels, to give the band estimates and stability of operation
of a wire. We prove the mask and kernel estimates at the end.

See Cm2.2, Cm4 and Ve. In particular, we can
equivalently measure the band (with tails) by moments at its native width
(`Band.moment`, `Band.of_moment`). This makes the preservation estimates
transparent, notably under convolution by narrower or comparable kernels.

All estimates at one wavelength scale (see CPU.Scale).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow

section
namespace CPU.Spec
open scoped Ultra.UPar

open Ultra Param MeasureTheory

/-! ## From moments to tails -/

variable [Scale] [Fact Scale.Ok]

private lemma scale : Scale.Ok := Fact.out

omit [Fact Scale.Ok] in
public lemma pow_bound {x y : Hy ℝ} {j : Hy ℕ} (hj : Std YY j) (h : x ≲[sub] y) :
    x ^ j ≲[sub] y ^ j :=
  h.pow_of_closed (sub_powers hj)

/-- A native moment estimate implies negligible tails beyond the native width. -/
public theorem negl_of_moment {w x a : Hy ℝ} (ha : Std YY a) (hx : 1 ≺[sub] x)
    (h : ∀ j : Hy ℕ, Std YY j → w * x ^ j ≲[sub] hh ^ a) :
    w ≺[powb] 1 := by
  obtain ⟨ε, hε, p, large⟩ := scale.strict_iff (x := x⁻¹) (a := 0) |>.mp (by ugrow [hx, scale.pos])
  have t : hh ^ (-ε) ≲[sub] x := by ugrow [large, hx, scale.pos]
  refine scale.negl_iff.mpr fun b hb => ?_
  let j : Hy ℕ := ⌈(b-a)/ε⌉₊
  have hj : Std YY j := by unfold j; ustd [ha, hb, hε]
  have s : hh ^ (a-b) ≲[sub] x ^ j := by
    refine Budget.Bound.trans ?_ (pow_bound hj t)
    refine Budget.Bound.trans (scale.rpow_le (b := -ε*(j : ℝ)) ?_) ?_
    · filter_upwards [p] with _ p
      linarith only [show b-a ≤ j*ε from (div_le_iff₀ p).mp (Nat.le_ceil _)]
    exact .of_ev_eq (scale.pos.mono fun h => Real.rpow_mul_natCast h.le ..)
  ugrow [h j hj, s, scale.pos]

/-! ## Moments -/

omit [Scale] [Fact Scale.Ok] in
private lemma se : Std YY e := by upar

private lemma small : hh ^ e ≺[sub] 1 := scale.strict_rpow se (by upar)

variable {a b : Hy ℝ} {f g : Hy Spec1}

local notation "rad" => hh ^ e

private lemma weight_radius (q : Hy ℝ) :
    1+|q| ≲[sub] 1+|(q-1)/rad| := by
  ugrow [small, scale.pos]

private lemma radius_moderate (q : Hy ℝ) :
    1+|(q-1)/rad| ≲[powb] 1+|q| := by
  ugrow [scale.powb_rpow se]

/-- Native moments for a banded signal. -/
public theorem Band.moment (hf : Band a f) (ha : Std YY a)
    {j : Hy ℕ} (hj : Std YY j) (q : Hy ℝ) :
    ‖f q‖ * (1+|(q-1)/rad|)^j ≲[CPU.sub] hh ^ a := by
  by_cases h : q - 1 ≲[CPU.sub] rad
  · exact (hf.bound q).mul_right (sub_powers hj (by ugrow [h]))
  · refine scale.negl_iff.mp ?_ a ha
    have cmp := (radius_moderate q).pow_of_closed (powb_powers hj)
    exact fun contra => hf.tails q h j hj (contra.trans (.mul .rfl cmp))

private theorem weight (hf : Band a f) (ha : Std YY a)
    {j : Hy ℕ} (hj : Std YY j) (q : Hy ℝ) :
    ‖f q‖ * (1+|q|)^j ≲[sub] hh ^ a :=
  Budget.Bound.trans (.mul .rfl (pow_bound hj (weight_radius q))) (hf.moment ha hj q)

/-- Converse: native moments imply the band (with tails). -/
public theorem Band.of_moment (ha : Std YY a) (hr : Ev (Rapid f))
    (hf : ∀ (j : Hy ℕ), Std YY j → ∀ q : Hy ℝ, ‖f q‖ * (1+|(q-1)/rad|)^j ≲[CPU.sub] hh ^ a) :
    Band a f := by
  refine ⟨hr, fun q => by simpa using hf 0 (.const _) q, fun q h j hj => ?_⟩
  have s : 1 ≺[CPU.sub] 1+|(q-1)/rad| := by ugrow [h, scale.pos]
  refine negl_of_moment ha s fun k hk => ?_
  simp only [mul_assoc]
  refine Budget.Bound.trans (.mul .rfl (.mul (pow_bound hj (weight_radius q)) .rfl)) ?_
  simpa only [pow_add] using hf (j+k) (hj.map₂ hk _) q

/-! ## Polynomial weights -/

private theorem weighted (hf : Band a f) (ha : Std YY a)
    {j : Hy ℕ} (hj : Std YY j) (hr : Ev (Rapid g))
    (hg : ∀ q : Hy ℝ, ‖g q‖ ≲[sub] ‖f q‖ * (1+|(q-1)/rad|)^j) :
    Band a g := by
  refine Band.of_moment ha hr fun k hk q => ?_
  refine Budget.Bound.trans (.mul (hg q) .rfl) ?_
  simpa only [pow_add, mul_assoc] using hf.moment ha (hj.map₂ hk (· + ·)) q

omit [Scale] [Fact Scale.Ok] in
public theorem Rapid.mul_offset_pow {f : Spec1} (hf : Rapid f) (span : ℝ) (j : ℕ) :
    Rapid ((fun q => (↑((q-1)/span) : ℂ)) ^ j * f) := by
  refine hf.mono ((Measurable.pow_const (by fun_prop) j).mul hf.meas)
    j (show 0 ≤ |span⁻¹|^j by positivity) ?_
  intro q
  rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_eq_mul_inv, abs_mul, mul_pow]
  calc
    _ ≤ (1+|q|)^j * |span⁻¹|^j * ‖f q‖ := by
      gcongr
      simpa only [abs_one, add_comm] using abs_sub q (1 : ℝ)
    _ = _ := by rw [mul_assoc, mul_comm]

omit [Fact Scale.Ok] in
private lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Bound.spec_swap {x y u v : Hy ℝ}
    (hx : x ≲[sub] v) (hy : y ≲[sub] u) : x * y ≲[sub] u * v :=
  (hx.mul hy).trans (.of_ev_eq (.of_forall (mul_comm ..)))

private theorem offset {span : Hy ℝ} {j : Hy ℕ} (hf : Band a f) (ha : Std YY a)
    (hs : rad ≲[sub] span) (hj : Std YY j) :
    Band a ((fun q => (↑((q-1)/span) : ℂ)) ^ j * f) := by
  refine weighted hf ha hj (hf.rapid.mono fun h => h.mul_offset_pow ..) fun q => ?_
  simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  exact .spec_swap (pow_bound hj (by ugrow [hs, scale.pos])) .rfl

private theorem weight_band (hf : Band a f) (ha : Std YY a)
    {j : Hy ℕ} (hj : Std YY j) :
    Band a (fun q => (q : ℂ)^j * f q) := by
  refine weighted hf ha hj (hf.rapid.mono fun h => h.weight _) fun q => ?_
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact .spec_swap (pow_bound hj (by ugrow [weight_radius q])) .rfl

/-! ## Bounding integrals by a test point -/

section
omit [Scale] [Fact Scale.Ok]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma test : ∃ C : ℝ, ∀ f : ℝ → E,
    ∃ x : ℝ, ‖∫ q, f q‖ ≤ C * (‖f x‖ * (1+|x|)^2) := by
  let c := ∫ q : ℝ, ((1+|q|)^2)⁻¹
  have hc : 0 < 1+c := add_pos_of_pos_of_nonneg one_pos (integral_nonneg (by intro; positivity))
  refine ⟨1+c, fun f => ?_⟩
  let F := ‖∫ q, f q‖
  by_contra! h
  have hf : 0 < F := lt_of_le_of_lt (by positivity) (h 0)
  have : F < F := calc
    F ≤ ∫ q, (F/(1+c)) * ((1+|q|)^2)⁻¹ := by
      refine norm_integral_le_of_norm_le (integrable_weight.const_mul _)
        (Filter.Eventually.of_forall fun q => ?_)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀' hc]
      exact (h q).le
    _ = F/(1+c) * c := integral_const_mul ..
    _ < F/(1+c) * (1+c) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_left _ one_pos) (div_pos hf hc)
    _ = F := div_mul_cancel₀ _ hc.ne'
  exact this.false

/-- Test-point estimate for integrals on the line. No integrability hypothesis needed. -/
public lemma int_test (f : Hy (ℝ → E)) :
    ∃ x : Hy ℝ, ‖∫ q, f q‖ ≲ ‖f x‖ * (1+|x|)^2 := by
  obtain ⟨C, h⟩ := test (E := E)
  obtain ⟨x, hx⟩ := ev_exists.mp (.of_forall (h f))
  exact ⟨x, by ugrow [hx]⟩

/-- Test-point estimate for integrals, with scaling. -/
public lemma int_test_scaled {μ : Hy ℝ} (hp : Ev (0 < μ)) (f : Hy (ℝ → E)) :
    ∃ x : Hy ℝ, ‖∫ q, f q‖ ≲ μ * ‖f x‖ * (1+|x|/μ)^2 := by
  obtain ⟨y, hy⟩ := int_test (fun q => f (μ*q))
  simp only [Measure.integral_comp_mul_left, norm_smul, Real.norm_eq_abs] at hy
  exact ⟨μ*y, by ugrow [hy, hp]⟩

end

/-! ## Integral bounds -/

private theorem l1_weight (hf : Band a f) (ha : Std YY a) {j : Hy ℕ} (hj : Std YY j) :
    (∫ q, ‖f q‖ * (1+|q|)^j) ≲[sub] hh ^ a := by
  obtain ⟨x, hx⟩ := int_test (fun q => ‖f q‖ * (1+|q|)^j)
  simp only [Real.norm_eq_abs] at hx
  refine Budget.Bound.trans ?_ (weight hf ha (hj.map (·+2)) x)
  simp only [pow_add]
  ugrow [hx]

omit [Fact Scale.Ok] in
private theorem l1_off (hf : Band a f) {A : Hy (Set ℝ)} (hm : Ev (MeasurableSet A))
    (hoff : ∀ q : Hy ℝ, Ev (q ∈ A) → ¬ q - 1 ≲[sub] rad)
    {j : Hy ℕ} (hj : Std YY j) :
    (∫ q in A, ‖f q‖ * (1+|q|)^j) ≺[powb] 1 := by
  let F : Hy (ℝ → ℝ) := fun q => ‖f q‖ * (1+|q|)^j
  obtain ⟨x, hx⟩ := int_test (A.indicator F)
  have cmp : (∫ q in A, F q) ≲[powb] A.indicator F x * (1+|x|)^2 := by
    refine Budget.Bound.trans
      (.of_ev_eq (hm.mono fun h => (integral_indicator (f := F) h).symm)) ?_
    simp only [Real.norm_eq_abs] at hx
    ugrow [hx]
  intro bad
  have big := bad.trans cmp
  by_cases h : Ev (x ∈ A)
  · have tail := hf.tails x (hoff x h) _ (hj.map (·+2))
    apply tail
    refine big.trans (.of_ev_eq ?_)
    filter_upwards [h] with _ h
    rw [Set.indicator_of_mem h, pow_add, ← mul_assoc]
  · have hz : Ev (A.indicator F x = 0) :=
      (ev_not.mpr h).mono fun h => Set.indicator_of_notMem h _
    apply ev_const.mp
    filter_upwards [hz, big.nz (.of_forall one_ne_zero)] with _ h hn
    exact hn (by rw [h, zero_mul])

private theorem syn_bound (hf : Band a f) (ha : Std YY a) (h u : Hy ℝ) :
    ‖syn h f u‖ ≲[sub] hh ^ a := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (hf.rapid.mono fun hf => norm_syn_le hf.integrable h u)) ?_
  simpa using l1_weight hf ha (.const 0)

omit [Scale] [Fact Scale.Ok] in
public theorem Rapid.norm_iteratedDeriv_syn {f : Spec1} (hf : Rapid f)
    (h u : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (syn h f) u‖ = |h|⁻¹^n * ‖syn h (fun q => (q : ℂ)^n * f q) u‖ := by
  rw [iteratedDeriv_syn (fun n _ => (hf.weight n).integrable) h le_top,
    Pi.smul_apply, norm_smul, norm_pow, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_div]

private theorem syn_deriv {h : Hy ℝ} (hf : Band a f) (ha : Std YY a) (hw : WaveOK h)
    {j : Hy ℕ} (hj : Std YY j) (u : Hy ℝ) :
    ‖iteratedDeriv j (syn h f) u‖ ≲[sub] hh ^ (a-j) := by
  refine Budget.Bound.trans (.of_ev_eq (hf.rapid.mono fun hf => hf.norm_iteratedDeriv_syn ..)) ?_
  have t : |h|⁻¹ ≲[sub] hh⁻¹ := by ugrow [hw.size]
  refine Budget.Bound.trans ((pow_bound hj t).mul (syn_bound (weight_band hf ha hj) ha h u))
    (.of_ev_eq ?_)
  filter_upwards [scale.pos] with _ p
  rw [Real.rpow_sub p, Real.rpow_natCast, inv_pow, ← div_eq_inv_mul]

/-! ## Convolution -/

omit [Fact Scale.Ok] in
private lemma split_radius {μ : Hy ℝ} (hp : Ev (0 < μ)) (hμ : μ ≲[sub] rad) (q y : Hy ℝ) :
    1+|(q-1)/rad| ≲[sub] (1+|(q-y-1)/rad|) * (1+|y|/μ) := by
  have h : Ev ((q-1)/rad = (q-y-1)/rad + y/rad) :=
    .of_forall (by intro; rw [← add_div, sub_right_comm, sub_add_cancel])
  ugrow [hp, hμ, h]

omit [Scale] [Fact Scale.Ok] in
public lemma spread_eq (f g : Spec1) (q : ℝ) :
    spread g f q = ∫ y, g y * f (q-y) := by
  rw [← integral_sub_left_eq_self _ _ q]
  simp only [sub_sub_cancel, spread]

private theorem band_spread {μ : Hy ℝ} {k : Hy ℕ}
    (hf : Band a f) (hg : Wash μ k b g) (hμ : μ ≲[sub] rad)
    (ha : Std YY a) (hb : Std YY b) :
    Band (a+b) (spread g f) := by
  refine Band.of_moment (ha.map₂ hb _) ?_ fun j hj q => ?_
  · filter_upwards [hf.rapid, hg.rapid_self] with _ f g using g.spread f
  simp only [spread_eq]
  obtain ⟨y, hy⟩ := int_test_scaled hg.pos (fun y => g y * f (q-y))
  refine Budget.Bound.trans ((sub.of_bound hy).mul (pow_bound hj (split_radius hg.pos hμ q y))) ?_
  have m := (hf.moment ha hj (q-y)).mul (hg.moment (hj.map (·+2)) y)
  refine Budget.Bound.trans ?_ (m.trans (.of_ev_eq (scale.pos.mono fun p => (Real.rpow_add p ..).symm)))
  refine .of_ev_eq (.of_forall ?_)
  intro
  have rearr (s t u v w z : ℝ) : s*(t*u)*v*(w*z) = u*w*(s*t*(z*v)) := by ring
  rw [norm_mul, mul_pow, pow_add, rearr]

/-! ## Application to masking -/

section
omit [Scale] [Fact Scale.Ok]

variable {F G H : Spec1}

public lemma Rapid.spread_integrand (hf : Rapid F) (hg : Rapid G) (q : ℝ) :
    Integrable (fun y => F (q-y)*G y) := by
  obtain ⟨c, hc⟩ := hf.bounded
  exact hg.integrable.bdd_mul
    ((hf.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun y => hc (q-y)))

public lemma spread_sub (hf : Rapid F) (hg : Rapid G) (hh : Rapid H) :
    spread (F-G) H = spread F H - spread G H := by
  funext q
  simp only [spread, Pi.sub_apply, sub_mul]
  exact integral_sub (hf.spread_integrand hh q) (hg.spread_integrand hh q)

public lemma widen_sub (μ : ℝ) (f g : Spec1) : widen μ (f-g) = widen μ f - widen μ g :=
  funext (fun _ => mul_sub ..)

end

section

variable {h H : Hy ℝ} {m : Hy Mask} {k : Hy ℕ}

public lemma WaveOK.mask_width (hw : WaveOK h) (hA : ApertureOK H) :
    h/H ≲[sub] rad := by
  refine Budget.Bound.trans ?_ (scale.rpow_le (a := 0.5) (by upar))
  ugrow [hw.size.1, hA.lower, scale.pos]

omit [Fact Scale.Ok] in
private lemma width_pos (hw : WaveOK h) (hA : ApertureOK H) : Ev (0 < h/H) :=
  (hw.pos.and hA.pos).mono (fun hp => div_pos hp.1 hp.2)

variable (hf : Band a f) (hm : Shell k b m) (hw : WaveOK h) (hA : ApertureOK H)

omit [Fact Scale.Ok] in
include hf hm hw hA in
private lemma mask_eq (hk : Ev (2 ≤ k)) :
    Ev (mask h H m.1 f = spread (widen (h/H) (core m.1)) f) := by
  filter_upwards [hf.rapid, hm.fit, hk, hw.pos, hA.pos] with _ f m k h H
  exact mask_spread (m.integrable k) f.integrable h H

variable [Wash.Laws] [Shell.Laws]
variable (ks : Std YY k) (hk : Ev (2 ≤ k)) (ha : Std YY a) (hb : Std YY b)

include hf hm hw hA ks hk ha hb

private lemma band_mask : Band (a+b) (mask h H m.1 f) :=
  (band_spread hf ((hm.wash ks hk).widen (width_pos hw hA)) (hw.mask_width hA) ha hb).congr
    ((mask_eq hf hm hw hA hk).mono Eq.symm)

variable {R : Hy ℝ}

private lemma cut_mask (hr : Ev (1 ≤ R)) :
    Band (a+b) (spread (widen (h/H) (cut R (core m.1))) f) :=
  band_spread hf (((hm.wash ks hk).cut (ks.map (·-2)) hr).widen (width_pos hw hA))
    (hw.mask_width hA) ha hb

private lemma cut_mask_diff {c : Hy ℝ} (hp : Ev (0 < R)) (hr : 1 ≺[sub] R) (hc : Std YY c) :
    Band c (spread (widen (h/H) (cut R (core m.1))) f - mask h H m.1 f) := by
  have mu := width_pos hw hA
  have hk' := ks.map (·-2)
  have hc' := hc.map₂ ha (· - ·)
  have hu := hm.wash ks hk
  have he := band_spread hf ((hu.cut_diff hb hc' hk' hp hr).widen mu) (hw.mask_width hA) ha hc'
  simp only [add_sub_cancel] at he
  refine he.congr ?_
  have hr1 : Ev (1 ≤ R) := by ugrow [hp, hr]
  have hc := (hu.cut hk' hr1).widen mu
  filter_upwards [mask_eq hf hm hw hA hk, hc.rapid_self, (hu.widen mu).rapid_self, hf.rapid]
    with _ e h1 h2 f
  rw [e, widen_sub, spread_sub h1 h2 f]

end

/-! ## Detuning -/

omit [Scale] [Fact Scale.Ok] in
public lemma norm_warp (h d ξ : ℝ) (f : Spec1) (q : ℝ) :
    ‖warp h d ξ f q‖ = |1+d|⁻¹ * ‖f (q/(1+d))‖ := by
  rw [warp_apply, norm_mul, norm_mul, Micro.norm_cis, mul_one, norm_inv,
    Complex.norm_real, Real.norm_eq_abs]

omit [Scale] [Fact Scale.Ok] in
public lemma Rapid.warp {f : Spec1} (hf : Rapid f) {d : ℝ} (hd : 0 < 1+d) (h ξ : ℝ) :
    Rapid (warp h d ξ f) := by
  have hc := hf.div_arg hd
  refine hc.mono ?_ 0 (show 0 ≤ |1+d|⁻¹ by positivity) (fun q => by rw [norm_warp, pow_zero, mul_one])
  rw [funext (warp_apply h d ξ f)]
  exact (measurable_const.mul (Micro.continuous_cis.measurable.comp
    (((measurable_id.div_const _).mul_const ξ).div_const h))).mul hc.meas

variable {d : Hy ℝ}

public lemma warp_positive (hd : d ≲[sub] rad) : Ev (0 < 1+d) := by ugrow [hd, small]

public lemma warp_size (hd : d ≲[sub] rad) : 1+d ≐[sub] 1 := by ugrow [hd, small]

private lemma warp_off (hd : d ≲[sub] rad) {q : Hy ℝ}
    (hq : ¬ q-1 ≲[sub] rad) : ¬ q/(1+d)-1 ≲[sub] rad := by
  have e : Ev (q-1 = (q/(1+d)-1)*(1+d) + d) := by
    filter_upwards [warp_positive hd] with _ hp
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul, ← sub_sub, sub_add_cancel]
  intro h
  exact hq ((Budget.Bound.of_ev_eq e).trans ((h.mul_right (warp_size hd).1).add hd))

private theorem band_warp {h ξ : Hy ℝ} (hf : Band a f) (hd : d ≲[sub] rad) :
    Band a (warp h d ξ f) := by
  have s := warp_size hd
  have c : |1+d|⁻¹ ≲[sub] 1 := by ugrow [s]
  refine ⟨(hf.rapid.and (warp_positive hd)).mono (fun h => h.1.warp h.2 ..), fun q => ?_,
    fun q hq j hj => ?_⟩
  · simp only [norm_warp]
    exact c.mul_left (hf.bound _)
  simp only [norm_warp]
  intro h
  apply hf.tails _ (warp_off hd hq) j hj
  refine h.trans (Budget.Bound.mono (.mul (c.mul_left .rfl) (pow_bound hj ?_)) sub_le_powb)
  ugrow [s]

/-! ## Algebra -/

private theorem dominated (hf : Band a f) (hb : Std YY b) (hr : Ev (Rapid g))
    (h : ∀ q : Hy ℝ, ‖g q‖ ≲[sub] ‖f q‖ * hh ^ b) : Band (a+b) g := by
  refine ⟨hr, fun q => ?_, fun q hq j hj bad => ?_⟩
  · ugrow [h q, hf.bound q, scale.pos]
  · apply hf.tails q hq j hj
    refine bad.trans (.mul ?_ .rfl)
    exact ((h q).mono sub_le_powb).trans (.mul_right .rfl (scale.powb_rpow hb).1)

private theorem band_smul {c : Hy ℂ} (hf : Band a f) (hb : Std YY b)
    (hc : ‖c‖ ≲[sub] hh ^ b) : Band (a+b) (c • f) := by
  refine dominated hf hb (hf.rapid.mono fun h => h.smul _) fun q => ?_
  simp only [Pi.smul_apply, norm_smul]
  exact hc.spec_swap .rfl

private theorem band_mul (hf : Band a f) (hg : Band b g) : Band (a+b) (f*g) := by
  refine ⟨(hf.rapid.and hg.rapid).mono (fun h => h.1.mul h.2), fun q => ?_, fun q hq j hj => ?_⟩
  · simp only [Pi.mul_apply, norm_mul]
    exact ((hf.bound q).mul (hg.bound q)).trans
      (.of_ev_eq (scale.pos.mono fun p => (Real.rpow_add p ..).symm))
  · simp only [Pi.mul_apply, norm_mul, mul_assoc]
    have h : ‖f q‖ ≲[powb] 1 := by simpa using (hf.tails q hq 0 (.const _)).bound
    exact fun bad => hg.tails q hq j hj (bad.trans (h.mul_left .rfl))

omit [Fact Scale.Ok] in
private lemma sum_weight {J : Type} {s : Hy (Finset J)} {f : Hy (J → ℂ)} {w c : Hy ℝ}
    (h : ∀ j : Hy J, Ev (j ∈ s) → ↑s.card * (‖f j‖ * w) ≲[sub] c) :
    ‖∑ j ∈ s, f j‖ * w ≲[sub] c := by
  have b : ‖∑ j ∈ s, w • f j‖ ≲[sub] c := by
    refine .norm_sum fun j hj => ?_
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [h j hj]
  simp only [← Finset.smul_sum, norm_smul, Real.norm_eq_abs] at b
  ugrow [b]

private theorem sum_cost {J : Type} {s : Hy (Finset J)} {f : Hy (J → Spec1)}
    (hb : Std YY b) (hs : ↑s.card ≲[sub] hh ^ b)
    (hf : ∀ j : Hy J, Ev (j ∈ s) → Band a (f j)) :
    Band (a+b) (∑ j ∈ s, f j) := by
  constructor
  · refine Ev.mono ?_ (fun h => Rapid.sum h)
    exact ev_forall.mpr fun j => ev_imp.mpr fun hj => (hf j hj).rapid
  · intro q
    simp only [Finset.sum_apply]
    refine .norm_sum fun j hj => ?_
    ugrow [(hf j hj).bound q, hs, scale.pos]
  · intro q hq k hk
    refine scale.negl_iff.mpr fun c hc => ?_
    simp only [Finset.sum_apply]
    refine sum_weight fun j hj => ?_
    refine (hs.mul (scale.negl_iff.mp ((hf j hj).tails q hq k hk) _ (hc.map₂ hb (· - ·)))).trans
      (.of_ev_eq ?_)
    filter_upwards [scale.pos] with _ p
    rw [← Real.rpow_add p, add_sub_cancel]

private theorem band_add (hf : Band a f) (hg : Band a g) : Band a (f+g) := by
  have h : Band (a+0) (∑ b : Bool, if b then f else g) := by
    refine sum_cost (.const _) ?_ fun j _ => ?_
    · simp only [Real.rpow_zero]; exact .const _
    by_cases h : Ev (j = true)
    · exact hf.congr (h.mono fun e => (ite_eq_left e).symm)
    · exact hg.congr ((ev_not.mpr h).mono fun e => (ite_eq_right e).symm)
  simpa using h

private theorem makeBandLaws [Shell.Laws] [Wash.Laws] : Band.Laws where
  add := band_add
  sum_cost := sum_cost
  mul := band_mul
  smul := band_smul
  dominated := dominated
  warp := band_warp
  mul_offset_pow := offset
  weight := weight
  l1_weight := l1_weight
  l1_off := l1_off
  syn_bound := syn_bound
  syn_deriv := syn_deriv
  spread := band_spread
  mask hf hm hw hA ks hk ha hb := band_mask hf hm hw hA ks hk ha hb
  cut_mask hf hm hw hA ks hk ha hb := cut_mask hf hm hw hA ks hk ha hb
  cut_mask_diff hf hm hw hA ks hk ha hb := cut_mask_diff hf hm hw hA ks hk ha hb

/-! ## Wire estimates -/

variable {F : Hy Frame} {k : Hy ℕ}

/-- Scalar version of `OutOK`. -/
private def Finish (F : Hy Frame) (k : Hy ℕ) (a : Hy ℝ) (f : Hy Spec1) : Prop :=
  Band a f ∧ ∀ u : Hy ℝ, ‖syn F.h f u‖ * (max 1 |u / F.H|)^k ≲[sub] hh ^ a

section
variable [Band.Laws]
omit [Fact Scale.Ok]

private theorem Finish.sum {J : Type} {s : Hy (Finset J)} {f : Hy (J → Spec1)}
    (hs : ↑s.card ≲[sub] 1)
    (hf : ∀ j : Hy J, Ev (j ∈ s) → Finish F k a (f j)) :
    Finish F k a (∑ j ∈ s, f j) := by
  refine ⟨Band.sum hs (fun j hj => (hf j hj).1), fun u => ?_⟩
  simp only [map_sum, Finset.sum_apply]
  exact sum_weight (fun j hj => hs.mul_left ((hf j hj).2 u))

/-- Preservation through balanced sums. -/
public theorem OutOK.sum {J : Type} {s : Hy (Finset J)} {f : Hy (J → Signal)}
    (hs : ↑s.card ≲[sub] 1)
    (hf : ∀ j : Hy J, Ev (j ∈ s) → OutOK F k a (f j)) :
    OutOK F k a (∑ j ∈ s, f j) := by
  refine ⟨SignalOK.sum hs (fun j hj => (hf j hj).signal), fun c hc u => ?_⟩
  simp only [Finset.sum_apply, map_sum]
  exact sum_weight (fun j hj => hs.mul_left ((hf j hj).decay c hc u))

public theorem OutOK.add {f g : Hy Signal} (hf : OutOK F k a f) (hg : OutOK F k a g) :
    OutOK F k a (f+g) := by
  refine ⟨hf.signal.add hg.signal, fun c hc u => ?_⟩
  simp only [Pi.add_apply, map_add]
  ugrow [hf.decay c hc u, hg.decay c hc u,
    show Ev (‖syn F.h (f c) u + syn F.h (g c) u‖ ≤
      ‖syn F.h (f c) u‖ + ‖syn F.h (g c) u‖) from .of_forall (norm_add_le ..)]

private theorem quad_band {a : Hy (Fin 4 → ℝ)} {f : Hy (Fin 4 → Spec1)}
    (hf : ∀ i : Fin 4, Band (a i) (f i)) :
    Band (∑ i, a i) (fun q => quad fun i => f i q) := by
  simp only [Fin.sum_univ_four]
  exact (((hf 0).mul (hf 1)).mul (hf 2).star).mul (hf 3).star

end

section
variable [Band.Laws]

private theorem X_pow {j : Hy ℕ} (h : FrameOK F) (ha : Std YY a) (hj : Std YY j)
    (hf : Band a f) : Band a (F.X ^ j * f) :=
  hf.mul_offset_pow ha ((scale.rpow_le (by upar)).trans h.span.2) hj

variable [Shell.Laws]

private theorem pulse {a : Hy (Fin 4 → ℝ)} {p : Hy Powers} {f : Hy (Fin 4 → Spec1)}
    (h : FrameOK F) (ha : Std YY a) (hp : Std YY p)
    (hf : ∀ i : Hy (Fin 4), Band (a i) (f i)) :
    Band (∑ i, a i) (F.pulse p f) := by
  unfold Frame.pulse
  refine Band.warp (X_pow h (by ustd [ha]) (hp.map _) (quad_band ?_)) h.dil
  intro i
  exact (hf i).mask_moment (ha.map (· i)) h.waveIn (h.aperIn i) (by ustd [hp])

private theorem mask_finish {m : Hy Mask} (h : FrameOK F)
    (ha : Std YY a) (hb : Std YY b) (ks : Std YY k) (hk : Ev (2 ≤ k))
    (hm : Shell k b m) (hf : Band a f) :
    Finish F k (a+b) (mask F.h F.H m.1 f) := by
  refine ⟨hf.mask hm h.wave h.aper ks hk ha hb, fun u => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (((hf.syn_bound ha F.h u).mul (hm.weight ks (u/F.H))).trans
      (.of_ev_eq (scale.pos.mono fun p => (Real.rpow_add p ..).symm)))
  filter_upwards [hf.rapid, hm.fit, hk, h.wave.pos, h.aper.pos] with _ f m k h H
  rw [f.syn_mask m k h H, Pi.mul_apply, norm_mul, ← mul_assoc, mul_comm _ ‖syn _ _ _‖]

private theorem out_mixed {a : Hy (Fin 4 → ℝ)} {f : Hy (Fin 4 → Signal)} {m : Hy Table}
    (h : FrameOK F) (ha : Std YY a) (hb : Std YY b) (ks : Std YY k) (hk : Ev (2 ≤ k))
    (hm : TableOK k b m) (hf : ∀ i : Hy (Fin 4), SignalOK (a i) (f i)) :
    OutOK F k ((∑ i, a i) + b) (play F m f) := by
  suffices ∀ c : Hy Chan, Ev (c ∈ channels) → Finish F k ((∑ i, a i) + b) (play F m f c) from
    ⟨fun c hc => (this c hc).1, fun c hc => (this c hc).2⟩
  intro c hc
  unfold play
  refine Finish.sum ?_ fun i hi => Finish.sum ?_ fun p hp => ?_
  · exact (std_inputs.map fun s => (s.card : ℝ)).level_bound.mono level_le_sub
  · exact (std_powers.map fun s => (s.card : ℝ)).level_bound.mono level_le_sub
  · exact mask_finish h (by ustd [ha]) hb ks hk (hm c hc i hi p hp)
      (pulse h ha (std_power hp) (fun j => hf j _ (hi.mono fun h => (mem_inputs _).mp h j)))

end

/-! ## Stability

We telescope explicitly in each of the four entries. Thus reversing masks
or working with pointwise errors in the temporal signal is unnecessary.
-/

section
omit [Scale] [Fact Scale.Ok]

private def vary {E : Type} [Sub E] (f g : Fin 4 → E) (j : Fin 4) : Fin 4 → E :=
  fun i => if i = j then f i - g i else if i < j then g i else f i

private lemma vary_map {E F : Type} [Sub E] [Sub F]
    (M : Fin 4 → E → F) (h : ∀ i x y, M i (x-y) = M i x - M i y)
    (f g : Fin 4 → E) (i j : Fin 4) :
    vary (fun k => M k (f k)) (fun k => M k (g k)) j i = M i (vary f g j i) := by
  unfold vary
  split_ifs
  · exact (h ..).symm
  · rfl
  · rfl

private lemma quad_sub (f g : Fin 4 → ℂ) :
    quad f - quad g = ∑ j, quad (vary f g j) := by
  rw [Fin.sum_univ_four]
  simp +decide only [quad, vary, ↓reduceIte, map_sub, mul_sub, sub_mul]
  abel

variable (F : Frame) (m n : Table) (f g : Fin 4 → Signal)

private lemma term_sub (p : Powers) (m : Mask) (r : Input) :
    F.term p m (fun i => f i (r i)) - F.term p m (fun i => g i (r i)) =
    ∑ j, F.term p m (fun i => vary f g j i (r i)) := by
  simp only [Frame.term, Frame.pulse, ← map_sub, ← mul_sub, ← map_sum, ← Finset.mul_sum]
  apply congrArg
  apply congrArg
  apply congrArg
  funext q
  let M (i : Fin 4) (x : Signal) := mask F.hIn (F.HIn i) (moment (p.1 i)) (x (r i)) q
  simp only [Finset.sum_apply, Pi.sub_apply]
  rw [quad_sub]
  have h (i : Fin 4) (x y : Signal) : M i (x-y) = M i x - M i y := by
    simp only [M, Pi.sub_apply, map_sub]
  exact Finset.sum_congr rfl fun j _ => congrArg quad (funext fun i => vary_map M h f g i j)

variable [UIdx]

private lemma play_sub :
    play F m f - play F m g = ∑ j, play F m (vary f g j) := by
  funext c
  simp only [play, Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, term_sub]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [UIdx] in
public lemma mask_sub_left (h H : ℝ) (m n f : Spec1) :
    mask h H (m-n) f = mask h H m f - mask h H n f := by
  simp only [mask_apply, ← map_sub, ← sub_mul]
  rfl

public lemma play_table_sub :
    play F (m-n) f = play F m f - play F n f := by
  funext c
  simp only [play, Frame.term, Pi.sub_apply, Prod.fst_sub, mask_sub_left, Finset.sum_sub_distrib]

private lemma telescope :
    play F m f - play F n g =
      play F (m-n) g + ∑ j, play F m (vary f g j) := by
  rw [play_table_sub, ← play_sub, add_comm, sub_add_sub_cancel]

end

section

variable {f g : Hy (Fin 4 → Signal)} {m n : Hy Table}

private lemma vary_signal
    (hf : ∀ i : Hy (Fin 4), SignalOK 0 (f i))
    (hg : ∀ i : Hy (Fin 4), SignalOK 0 (g i))
    (hfg : ∀ i : Hy (Fin 4), SignalOK a (f i - g i))
    (j i : Hy (Fin 4)) :
    SignalOK (if i=j then a else 0) (vary f g j i) := by
  by_cases e : Ev (i=j)
  · exact ((hfg i).mono (e.mono fun e => (ite_eq_left e).le)).congr
      (e.mono fun e => (ite_eq_left e).symm)
  have e := ev_not.mpr e
  apply SignalOK.mono _ (e.mono fun e => (ite_eq_right e).le)
  by_cases l : Ev (i < j)
  · exact (hg i).congr ((e.and l).mono fun h => by rw [vary, ite_eq_right h.1, ite_eq_left h.2])
  · exact (hf i).congr ((e.and (ev_not.mpr l)).mono fun h => by rw [vary, ite_eq_right h.1, ite_eq_right h.2])

variable [Shell.Laws] [Band.Laws]

private theorem stable
    (h : FrameOK F) (ha : Std YY a) (ks : Std YY k) (hk : Ev (2 ≤ k))
    (hm : TableOK k 0 m) (_ : TableOK k 0 n) (hmn : TableOK k a (m-n))
    (hf : ∀ i : Hy (Fin 4), SignalOK 0 (f i))
    (hg : ∀ i : Hy (Fin 4), SignalOK 0 (g i))
    (hfg : ∀ i : Hy (Fin 4), SignalOK a (f i - g i)) :
    OutOK F k a (play F m f - play F n g) := by
  simp only [telescope]
  apply OutOK.add
  · simpa using out_mixed h (.const (fun _ => 0)) ha ks hk hmn hg
  refine OutOK.sum (.const _) fun j _ => ?_
  have hj : Std YY j :=
    .of_mem_finite (.const Set.univ) (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  simpa using out_mixed h (ha.map₂ hj (fun a j i => if i=j then a else 0)) (.const 0) ks hk
    hm (vary_signal hf hg hfg j)

private theorem makeFrameLaws : FrameOK.Laws where
  mul_X_pow := X_pow
  pulse_mixed := pulse
  out_mixed := out_mixed
  stable := stable

end

end CPU.Spec
end

namespace CPU.Spec
open scoped Ultra.LocalTactic

open Ultra Param MeasureTheory
open scoped ContDiff

/-! ## The mask algebra -/

public lemma Fit.sum {J : Type*} {k : ℕ} {s : Finset J} {m : J → Mask}
    (hm : ∀ j ∈ s, Fit k (m j)) : Fit k (∑ j ∈ s, m j) :=
  Finset.sum_induction m (Fit k) (fun _ _ => Fit.add) Fit.zero hm

variable [Scale] {a b : Hy ℝ} {f g : Hy Spec1} {m n : Hy Mask} {j k l : Hy ℕ}

private lemma of_std_bound {x : Hy ℝ} (hx : Std YY x) : x ≲[sub] 1 :=
  hx.level_bound.mono level_le_sub

/-- Convenience form of the Leibniz estimate. -/
private lemma leibniz_estimate {w c v : Hy ℝ} (hj : Std YY j)
    (hf : Ev (ContDiff ℝ j f)) (hg : Ev (ContDiff ℝ j g))
    (h : ∀ i : Hy ℕ, Ev (i ≤ j) → Std YY i →
      ‖iteratedDeriv i f v‖ * (‖iteratedDeriv (j-i) g v‖ * w) ≲[sub] c) :
    ‖iteratedDeriv j (f*g) v‖ * w ≲[sub] c := by
  refine Budget.Bound.trans (.of_ev_eq ((hf.and hg).mono fun h => congrArg (fun x => ‖x‖ * w)
    (iteratedDeriv_mul h.1.contDiffAt h.2.contDiffAt))) ?_
  refine sum_weight fun i hi => ?_
  have hij : Ev (i ≤ j) := by simpa [Nat.lt_succ_iff] using hi
  have si := hj.of_le hij
  simp only [norm_mul, mul_assoc, Finset.card_range]
  exact .mul_left (of_std_bound (by ustd [hj]))
    (.mul_left (of_std_bound (by ustd [hj, si])) (h i hij si))

private def Tip (a : Hy ℝ) (f : Hy Spec1) : Prop :=
  Ev (ContDiff ℝ ∞ f) ∧ Edge a f

namespace Tip

lemma of_std (h : Std YY f) (hf : Ev (ContDiff ℝ ∞ f)) : Tip 0 f := by
  refine ⟨hf, fun j hj v hv => ?_⟩
  have bound : Ev (∃ c, ∀ x, |x| ≤ 2 → ‖iteratedDeriv j f x‖ ≤ c) := by
    filter_upwards [hf] with _ hf
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
      (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
        (hf.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).continuousOn
  obtain ⟨c, hc, h⟩ := (Std.ev_exists (k := YY) (by ustd [h, hj])).mp bound
  simp only [Real.rpow_zero]
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    ((h.and hv).mono fun h => h.1 _ h.2)) (of_std_bound hc)

lemma diff (hf : Tip a f) (j : Hy ℕ) : Ev (ContDiff ℝ j f) :=
  hf.1.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)

lemma deriv (hf : Tip a f) : Tip a (deriv f) :=
  ⟨hf.1.mono fun h => by apply ContDiff.deriv'; simpa,
    fun j hj v hv => by
      simpa only [iteratedDeriv_succ'] using hf.2 _ (hj.map (·+1)) v hv⟩

lemma add (hf : Tip a f) (hg : Tip a g) : Tip a (f+g) := by
  refine ⟨(hf.1.and hg.1).mono (fun h => h.1.add h.2), fun j hj v hv => ?_⟩
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((hf.2 j hj v hv).add (hg.2 j hj v hv))
  filter_upwards [hf.diff j, hg.diff j] with _ hf hg
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
  exact norm_add_le ..

lemma sum_edge {J : Type} {s : Hy (Finset J)} {f : Hy (J → Spec1)}
    (hs : ↑s.card ≲[sub] 1) (hf : ∀ i : Hy J, Ev (i ∈ s) → Tip a (f i)) :
    Edge a (∑ i ∈ s, f i) := by
  intro j hj v hv
  have h : Ev (∀ i ∈ s, ContDiffAt ℝ j (f i) v) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      ((hf i hi).diff j).mono fun h => h.contDiffAt
  refine Budget.Bound.trans
    (.of_ev_eq (h.mono fun h => congrArg _ (iteratedDeriv_sum h))) ?_
  exact .norm_sum fun i hi => hs.mul_left ((hf i hi).2 j hj v hv)

variable [Fact Scale.Ok]

lemma mul (hf : Tip a f) (hg : Tip b g) : Tip (a+b) (f*g) := by
  refine ⟨(hf.1.and hg.1).mono (fun h => h.1.mul h.2), fun j hj v hv => ?_⟩
  have h := leibniz_estimate (w := 1) (c := hh^(a+b)) (v := v) hj (hf.diff j) (hg.diff j)
  simp only [mul_one] at h
  exact h fun i _ hi =>
    ((hf.2 i hi v hv).mul (hg.2 (j-i) (by ustd [hj, hi]) v hv)).trans
      (.of_ev_eq (scale.pos.mono fun p => (Real.rpow_add p ..).symm))

lemma mul_left (hf : Tip 0 f) (hg : Tip a g) : Tip a (f*g) := by
  simpa only [zero_add] using hf.mul hg

end Tip

private lemma tipL (hm : Shell k a m) : Tip a m.1 := ⟨hm.fit.mono Fit.smooth, hm.left⟩
private lemma tipR (hm : Shell k a m) : Tip a m.2 := ⟨hm.fit.mono Fit.smooth_out, hm.right⟩

private lemma shell_add (hm : Shell k a m) (hn : Shell k a n) : Shell k a (m+n) :=
  ⟨(hm.fit.and hn.fit).mono (fun h => h.1.add h.2),
    ((tipL hm).add (tipL hn)).2, ((tipR hm).add (tipR hn)).2⟩

private lemma shell_sum {J : Type} {s : Hy (Finset J)} {m : Hy (J → Mask)}
    (hs : ↑s.card ≲[sub] 1) (hm : ∀ i : Hy J, Ev (i ∈ s) → Shell k a (m i)) :
    Shell k a (∑ i ∈ s, m i) := by
  constructor
  · exact Ev.mono (ev_forall.mpr fun i => ev_imp.mpr fun hi => (hm i hi).fit) Fit.sum
  · simp only [Prod.fst_sum]
    exact Tip.sum_edge hs fun i hi => tipL (hm i hi)
  · simp only [Prod.snd_sum]
    exact Tip.sum_edge hs fun i hi => tipR (hm i hi)

private lemma shell_std (sm : Std YY m) (hm : Ev (Fit k m)) : Shell k 0 m :=
  ⟨hm, (Tip.of_std (sm.map Prod.fst) (hm.mono Fit.smooth)).2,
    (Tip.of_std (sm.map Prod.snd) (hm.mono Fit.smooth_out)).2⟩

variable [Fact Scale.Ok]

private lemma shell_mul (hm : Shell k a m) (hn : Shell l b n) : Shell (k+l) (a+b) (m*n) :=
  ⟨(hm.fit.and hn.fit).mono (fun h => h.1.mul h.2),
    ((tipL hm).mul (tipL hn)).2, ((tipR hm).mul (tipR hn)).2⟩

private lemma edge_smul {c : Hy ℂ} (hf : Edge a f) (hc : ‖c‖ ≲[sub] hh ^ b) :
    Edge (a+b) (c • f) := by
  intro j hj v hv
  simp only [iteratedDeriv_const_smul_field, norm_smul]
  exact (hc.spec_swap (hf j hj v hv)).trans
    (.of_ev_eq (scale.pos.mono fun p => (Real.rpow_add p ..).symm))

private lemma shell_smul {c : Hy ℂ} (hm : Shell k a m) (hc : ‖c‖ ≲[sub] hh ^ b) :
    Shell k (a+b) (c • m) :=
  ⟨hm.fit.mono (fun h => h.smul _), edge_smul hm.left hc, edge_smul hm.right hc⟩

private lemma shell_diff (hm : Shell k a m) (hk : Std YY k) :
    Shell k a (Mask.diff k m) := by
  refine ⟨hm.fit.mono Fit.diff, (tipL hm).deriv.2, ?_⟩
  have hp := tipR hm
  have pos : Tip 0 arg :=
    Tip.of_std (.const _) (.of_forall Complex.ofRealCLM.contDiff)
  have neg : Tip 0 (-arg) :=
    Tip.of_std (.const _) (.of_forall Complex.ofRealCLM.contDiff.neg)
  have c : Tip 0 (fun _ => (k : ℂ)) :=
    Tip.of_std (by ustd [hk]) (.of_forall contDiff_const)
  exact (neg.mul_left ((c.mul_left hp).add (pos.mul_left hp.deriv))).2

private lemma shell_arg_power (hm : Shell k a m) (hj : Std YY j) (hk : Ev (j ≤ k)) :
    Shell (k-j) a (arg^j*m.1, m.2) := by
  refine ⟨(hm.fit.and hk).mono (fun h => h.1.arg_power h.2), ?_, hm.right⟩
  have t : Tip 0 (arg^j) :=
    Tip.of_std (by ustd [hj]) (.of_forall (Complex.ofRealCLM.contDiff.pow j))
  exact (t.mul_left (tipL hm)).2

private lemma shell_pow (hm : Shell k a m) (hl : Std YY l) :
    Shell (k*l) (a*l) (m^l) := by
  refine Local.induction (P := fun i : Hy ℕ => Shell (k*i) (a*i) (m^i))
    (by show_local) ?_ ?_ l hl
  · simp only [Nat.cast_zero, mul_zero, pow_zero]
    exact shell_std (.const _) (.of_forall Fit.one)
  · intro i _ ih
    simp only [mul_add, Nat.cast_add, Nat.cast_one, mul_one, pow_succ]
    exact shell_mul ih hm

omit [Fact Scale.Ok] in
private lemma shell_weight (hm : Shell k a m) (v : Hy ℝ) :
    ‖m.1 v‖ * (max 1 |v|)^k ≲[sub] hh ^ a := by
  by_cases h : Ev (|v| ≤ 1)
  · refine Budget.Bound.trans (.of_ev_eq ?_) (hm.left.bound (h.mono fun h => h.trans (by norm_num)))
    filter_upwards [h] with _ h
    rw [max_eq_left h, one_pow, mul_one]
  have h : Ev (1 ≤ |v|) := (ev_not.mpr h).mono le_of_not_ge
  refine Budget.Bound.trans (.of_ev_eq ?_) (hm.right.bound (v := v⁻¹) ?_)
  · filter_upwards [hm.fit, h] with _ hm h
    have p := one_pos.trans_le h
    rw [max_eq_right h, hm.match_eq _ (abs_pos.mp p), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, inv_pow, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ p.ne'), one_mul]
  · filter_upwards [h] with _ h
    rw [abs_inv]
    exact (inv_le_one_of_one_le₀ h).trans (by norm_num)

private lemma shell_deriv_weight (hm : Shell k a m) (hk : Std YY k)
    {j : Hy ℕ} (hj : Std YY j) (v : Hy ℝ) :
    ‖iteratedDeriv j m.1 v‖ * (max 1 |v|)^k ≲[sub] hh ^ a := by
  refine Local.induction (P := fun i : Hy ℕ => ∀ m : Hy Mask, Shell k a m →
      ‖iteratedDeriv i m.1 v‖ * (max 1 |v|)^k ≲[sub] hh ^ a)
    (by show_local) ?_ ?_ j hj m hm
  · simp only [iteratedDeriv_zero]
    exact fun _ h => shell_weight h v
  · intro i _ ih m hm
    simp only [iteratedDeriv_succ']
    exact ih (Mask.diff k m) (shell_diff hm hk)

/-! ## From masks to convolution kernels

A decay of two powers already yields integrability. To get derivative
bounds on the kernel, apply the same argument to the symbol multiplied
by a monomial, with exterior order reduced by its degree.
-/

section
omit [Scale] [Fact Scale.Ok]
variable {k : ℕ} {m : Mask} (hm : Fit k m) (hk : 2 ≤ k)
include hm hk

public lemma Fit.integrable_moment (i : ℕ) (hi : (i : ℕ∞) ≤ ↑(k-2 : ℕ)) :
    Integrable (fun v : ℝ => (v : ℂ)^i * m.1 v) := by
  have hi : i ≤ k-2 := by exact_mod_cast hi
  exact (hm.arg_power (hi.trans (Nat.sub_le ..))).integrable (by omega)

public lemma Fit.core_deriv {i : ℕ} (hi : i ≤ k-2) :
    iteratedDeriv i (core m.1) = (-Complex.I)^i • core (arg^i * m.1) := by
  simpa only [Complex.ofReal_one, div_one] using! iteratedDeriv_proj (hm.integrable_moment hk)
    1 (n := i) (by exact_mod_cast hi)

public lemma Fit.core_rapid {i : ℕ} (hi : i ≤ k-2) :
    Rapid (iteratedDeriv i (core m.1)) := by
  rw [hm.core_deriv hk hi]
  exact ((hm.arg_power (hi.trans (Nat.sub_le ..))).kernel_rapid (by omega)).smul _

public lemma Fit.core_smooth : ContDiff ℝ (k-2 : ℕ) (core m.1) :=
  contDiff_proj (hm.integrable_moment hk) 1

private lemma weighted_core (j : ℕ) (q : ℝ) :
    ‖core m.1 q‖ * |q|^j =
      ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖syn (-1) (iteratedDeriv j m.1) q‖ := by
  rw [core, proj_eq, Complex.ofReal_one, mul_one, Pi.smul_apply, norm_smul,
    syn_iteratedDeriv hm.smooth (fun n _ => hm.integrable_iteratedDeriv hk n) le_top,
    norm_mul, norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    norm_neg, norm_one, div_one, one_mul, mul_comm (|q|^j), mul_assoc]

end

section
variable (hm : Shell k a m) (sk : Std YY k) (hk : Ev (2 ≤ k))
include hm sk hk

private lemma mask_l1 (hj : Std YY j) :
    (∫ v, ‖iteratedDeriv j m.1 v‖) ≲[sub] hh ^ a := by
  obtain ⟨v, h⟩ := int_test (fun v => ‖iteratedDeriv j m.1 v‖)
  have cmp : (1+|v|)^2 ≲[sub] (max 1 |v|)^k := by
    have i : 1+|v| ≲[sub] max 1 |v| := .add
      (.of_le (.of_forall zero_le_one) (.of_forall (le_max_left ..)))
      (.of_le (.of_forall (abs_nonneg _)) (.of_forall (le_max_right ..)))
    refine (i.pow 2).trans (.of_le (.of_forall (sq_nonneg _)) ?_)
    exact hk.mono fun hk => pow_le_pow_right₀ (le_max_left ..) hk
  refine Budget.Bound.trans ?_ (shell_deriv_weight hm sk hj v)
  simp only [Real.norm_eq_abs] at h
  ugrow [h, cmp]

private lemma core_bound (hj : Std YY j) (q : Hy ℝ) :
    ‖core m.1 q‖ * |q|^j ≲[sub] hh ^ a := by
  refine Budget.Bound.trans (.of_ev_eq ((hm.fit.and hk).mono fun h => weighted_core h.1 h.2 ..)) ?_
  refine .mul_left (.const _) (Budget.Bound.trans ?_ (mask_l1 hm sk hk hj))
  exact .of_le (.of_forall (norm_nonneg _)) ((hm.fit.and hk).mono fun h =>
    norm_syn_le (h.1.integrable_iteratedDeriv h.2 _) ..)

private lemma core_weight (hj : Std YY j) (q : Hy ℝ) :
    ‖core m.1 q‖ * (1+|q|)^j ≲[sub] hh ^ a := by
  rcases sub.total 1 |q| with h|h
  · exact Budget.Bound.trans (.mul .rfl (pow_bound hj (h.add .rfl))) (core_bound hm sk hk hj q)
  · have b : ‖core m.1 q‖ ≲[sub] hh ^ a := by
      simpa using core_bound hm sk hk (.const 0) q
    exact b.mul_right (sub_powers hj (.add .rfl h))

private lemma shell_wash : Wash 1 (k-2) a (core m.1) := by
  refine ⟨.of_forall one_pos,
    (hm.fit.and hk).mono (fun h => h.1.core_smooth h.2),
    (hm.fit.and hk).mono (fun h _ hi => h.1.core_rapid h.2 hi), ?_⟩
  intro i hi j hj q
  simp only [one_pow, one_mul, div_one]
  have hi' : Ev (i ≤ k) := hi.mono fun hi => hi.trans (Nat.sub_le ..)
  have si := sk.of_le hi'
  have hk' : Ev (2 ≤ k-i) := by filter_upwards [hk, hi]; omega
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (core_weight (shell_arg_power hm si hi') (by ustd [sk, si]) hk' hj q)
  filter_upwards [hm.fit, hk, hi] with _ hm hk hi
  rw [hm.core_deriv hk hi, Pi.smul_apply, norm_smul, norm_pow, norm_neg,
      Complex.norm_I, one_pow, one_mul]

end

private theorem makeShellLaws : Shell.Laws where
  add := shell_add
  sum := shell_sum
  smul := shell_smul
  mul := shell_mul
  pow := shell_pow
  of_std := shell_std
  diff := shell_diff
  arg_power := shell_arg_power
  deriv_weight := shell_deriv_weight
  wash := shell_wash

/-! ## Further kernel estimates -/

omit [Scale] [Fact Scale.Ok] in
public lemma iteratedDeriv_div_arg {f : Spec1} {i : ℕ} (hf : ContDiff ℝ i f) (μ : ℝ) :
    iteratedDeriv i (fun q => f (q/μ)) = fun q => μ⁻¹^i • iteratedDeriv i f (q/μ) := by
  simp only [div_eq_inv_mul]
  exact iteratedDeriv_comp_const_smul hf _

omit [Scale] [Fact Scale.Ok] in
public lemma iteratedDeriv_widen {f : Spec1} {i : ℕ} (hf : ContDiff ℝ i f) (μ : ℝ) :
    iteratedDeriv i (widen μ f) =
      ((μ : ℂ)^(i+1))⁻¹ • (fun q => iteratedDeriv i f (q/μ)) := by
  change iteratedDeriv i ((μ : ℂ)⁻¹ • (fun q => f (q/μ))) = _
  funext q
  rw [iteratedDeriv_const_smul_field, iteratedDeriv_div_arg hf]
  dsimp only
  rw [Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_inv, inv_pow,
    smul_eq_mul, ← mul_assoc, ← mul_inv, ← pow_succ']
  rfl

variable {μ R : Hy ℝ}

omit [Fact Scale.Ok] in
private lemma wash_widen (hf : Wash 1 k a f) (hp : Ev (0 < μ)) :
    Wash μ k a (widen μ f) := by
  refine ⟨hp, hf.diff.mono (fun h => contDiff_const.mul (h.comp (contDiff_id.div_const _))),
    ?_, ?_⟩
  · filter_upwards [hp, hf.diff, hf.rapid] with _ p d h i hi
    rw [iteratedDeriv_widen (d.of_le (by exact_mod_cast hi))]
    exact ((h i hi).div_arg p).smul _
  · intro i hi j hj q
    refine Budget.Bound.trans (.of_ev_eq ?_) (hf.weight i hi j hj (q/μ))
    filter_upwards [hp, hf.diff, hi] with _ p d hi
    rw [iteratedDeriv_widen (d.of_le (by exact_mod_cast hi)),
      Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos p, mul_inv_cancel_left₀ (pow_ne_zero _ p.ne'), one_pow, one_mul, div_one]

omit [Fact Scale.Ok] in
private lemma wash_l1_weight (hf : Wash μ k a f) {i j : Hy ℕ}
    (hi : Ev (i ≤ k)) (hj : Std YY j) :
    μ^i * (∫ q, ‖iteratedDeriv i f q‖ * (1+|q|/μ)^j) ≲[sub] hh ^ a := by
  obtain ⟨q, h⟩ := int_test_scaled hf.pos (fun q => ‖iteratedDeriv i f q‖ * (1+|q|/μ)^j)
  refine Budget.Bound.trans ?_ (hf.weight i hi _ (hj.map (·+2)) q)
  simp only [Real.norm_eq_abs] at h
  simp only [pow_succ]
  ugrow [h]

private lemma win_weight (hj : Std YY j) (v : Hy ℝ) :
    ‖iteratedDeriv j win v‖ ≲[sub] 1 := by
  let := makeShellLaws
  simpa only [momentMask_left, moment_base, pow_zero, mul_one, Real.rpow_zero] using
    (Shell.momentMask (.const 0) (.const 0)).deriv_weight (.const _) hj v

private lemma win_cut_weight (hj : Std YY j) (hr : Ev (1 ≤ R)) (v : Hy ℝ) :
    ‖iteratedDeriv j (fun v => win (v/R)) v‖ ≲[sub] 1 := by
  simp only [iteratedDeriv_div_arg (win_smooth.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul, Real.norm_eq_abs]
  exact .mul_left (sub_powers hj (by ugrow [hr])).abs (win_weight hj _)

private lemma wash_cut (hf : Wash 1 k a f) (sk : Std YY k) (hr : Ev (1 ≤ R)) :
    Wash 1 k a (cut R f) := by
  have smooth (R : ℝ) (i : ℕ) : ContDiff ℝ i (fun v => win (v/R)) :=
    (win_smooth.comp (contDiff_id.div_const R)).of_le (WithTop.coe_le_coe.mpr le_top)
  have d : Ev (ContDiff ℝ k (cut R f)) := hf.diff.mono fun h => (smooth ..).mul h
  refine ⟨hf.pos, d, ?_, ?_⟩
  · filter_upwards [d, hr] with _ d hr i hi
    exact Rapid.compact (d.continuous_iteratedDeriv i (by exact_mod_cast hi))
      (compact_iteratedDeriv (compact_of_supp fun q h => cut_zero (one_pos.trans_le hr) h.le _) _)
  · intro i hi j hj q
    have df : Ev (ContDiff ℝ i f) := by
      filter_upwards [hf.diff, hi] with _ d hi using d.of_le (by exact_mod_cast hi)
    simp only [one_pow, one_mul]
    refine leibniz_estimate (sk.of_le hi) (.of_forall (smooth R _)) df fun u _ su => ?_
    refine (win_cut_weight su hr q).mul_left ?_
    simpa only [one_pow, one_mul] using
      hf.weight (i-u) (hi.mono fun e => (Nat.sub_le ..).trans e) j hj q

omit [Fact Scale.Ok] in
public lemma Wash.sub (hf : Wash μ k a f) (hg : Wash μ k a g) : Wash μ k a (f-g) := by
  have eq : Ev (∀ i : ℕ, i ≤ k →
      iteratedDeriv i (f-g) = iteratedDeriv i f - iteratedDeriv i g) := by
    filter_upwards [hf.diff, hg.diff] with _ df dg i hi
    funext q
    exact iteratedDeriv_sub (df.of_le (by exact_mod_cast hi)).contDiffAt
      (dg.of_le (by exact_mod_cast hi)).contDiffAt
  refine ⟨hf.pos, (hf.diff.and hg.diff).mono (fun h => h.1.sub h.2), ?_, ?_⟩
  · filter_upwards [hf.rapid, hg.rapid, eq] with _ hf hg eq i hi
    rw [eq i hi, sub_eq_add_neg]
    exact (hf i hi).add (hg i hi).neg
  · intro i hi j hj q
    have h : Ev (‖iteratedDeriv i (f-g) q‖ ≤
        ‖iteratedDeriv i f q‖ + ‖iteratedDeriv i g q‖) := by
      filter_upwards [eq, hi] with _ e hi
      rw [e i hi]
      exact norm_sub_le ..
    ugrow [h, hf.weight i hi j hj q, hg.weight i hi j hj q]

omit [Scale] [Fact Scale.Ok] in
public lemma iteratedDeriv_cut_diff_eq_zero {q R : ℝ} (h : |q| < R) (f : Spec1) (i : ℕ) :
    iteratedDeriv i (cut R f - f) q = 0 := by
  have p := (abs_nonneg _).trans_lt h
  have eq : Filter.EventuallyEq (nhds q) (cut R f - f) 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with v hv
    have hv' : |v/R| ≤ 1 := by
      rw [abs_div, abs_of_pos p, div_le_one p]
      exact hv.le
    rw [Pi.sub_apply, cut, win_one hv', one_mul, sub_self, Pi.zero_apply]
  rw [eq.iteratedDeriv_eq i, iteratedDeriv_const_zero]

private lemma wash_cut_diff (hf : Wash 1 k a f) (ha : Std YY a) (hb : Std YY b)
    (sk : Std YY k) (hp : Ev (0 < R)) (hr : 1 ≺[sub] R) : Wash 1 k b (cut R f - f) := by
  have h := (wash_cut (R := R) hf sk (by ugrow [hp, hr])).sub hf
  refine ⟨h.pos, h.diff, h.rapid, fun i hi j hj q => ?_⟩
  by_cases e : Ev (|q| < R)
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [e] with _ e
    rw [iteratedDeriv_cut_diff_eq_zero e, norm_zero, mul_zero, zero_mul]
  have s : 1 ≺[sub] 1+|q|/1 := by ugrow [hr, hp, e]
  refine scale.negl_iff.mp (negl_of_moment ha s ?_) b hb
  intro u hu
  simpa only [mul_assoc, pow_add] using h.weight i hi (j+u) (by ustd [hj, hu]) q

private theorem makeWashLaws : Wash.Laws where
  widen := wash_widen
  cut := wash_cut
  cut_diff := wash_cut_diff
  l1_weight := wash_l1_weight

attribute [local instance] makeShellLaws makeWashLaws makeBandLaws

omit [Scale] [Fact Scale.Ok] in
public theorem makeSpecTheory : SpecTheory where
  shell := makeShellLaws
  wash := makeWashLaws
  band := makeBandLaws
  play := makeFrameLaws

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.makeSpecTheory

end CPU.Spec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
