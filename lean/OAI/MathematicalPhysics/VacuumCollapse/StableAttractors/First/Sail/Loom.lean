module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

/-!
# Real part of a multiplier

Basic kernel formulas. To allow unrestricted linear rewrites, we use
a total linear extension of integration; thus `op` agrees with the
integral formula under integrability but in general isn't zero by default.
Then dyadic operator calculus:

* `Rack` carries radial frequency P, angular width, and kernel stretch A.
* `Weave` is the normalized symbol class with smooth compact control
  after stretching. World parameters pay unit costs horizontally
  and inverse-width costs vertically.
* `castoff` applies such a symbol to a scalar field (with global
  estimates `Fabric`), evaluated at world point x and acting on the
  horizontal argument.
* Differentiating this operator: `castoff_left`, `castoff_right`.
  `exchange` passes an input derivative to a frequency factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false
set_option synthInstance.maxSize 512

public section
noncomputable section

open Torus MeasureTheory
open scoped Accelerate

local notation "Scalar" => X 4 → ℝ

/-! ## The total operator and its linearity -/

private def tone (b : ℂ) (y ξ : X 4) := (cvol 4 * b * wave (-y) ξ).re

/-- Total linear kernel. -/
def kern (b : ℂ) (L : Scalar) (y : X 4) : ℝ :=
  Hamel.integral volume fun ξ => tone b y ξ * L ξ

/-- Total bilinear multiplier. -/
def op (b : ℂ) (L f : Scalar) (x : X 4) : ℝ :=
  Hamel.integral volume fun y => kern b L y * f (x+y)

section linear

variable (b : ℂ)

private def kernL (y : X 4) : Scalar →ₗ[ℝ] ℝ :=
  (Hamel.integral volume).comp (LinearMap.mulLeft ℝ (tone b y))

private def opL (f : Scalar) (x : X 4) : Scalar →ₗ[ℝ] ℝ :=
  ((Hamel.integral volume).comp (.pi fun y => (kernL b y).smulRight (f (x+y)))).copy
    (fun L => op b L f x) rfl

private def opF (L : Scalar) (x : X 4) : Scalar →ₗ[ℝ] ℝ :=
  ((Hamel.integral volume).comp (.pi fun y => kern b L y • (LinearMap.proj (x+y) : Scalar →ₗ[ℝ] ℝ))).copy
    (fun f => op b L f x) rfl

variable {α : Type} (s : Finset α) (L M f g : Scalar) (x : X 4) (r : ℝ)

theorem op_add : op b (fun ξ => L ξ + M ξ) f x = op b L f x + op b M f x :=
  map_add (opL b f x) L M

theorem op_sub : op b (fun ξ => L ξ - M ξ) f x = op b L f x - op b M f x :=
  map_sub (opL b f x) L M

theorem op_scale : op b (fun ξ => r * L ξ) f x = r * op b L f x :=
  map_smul (opL b f x) r L

theorem op_sum (a : α → Scalar) :
    op b (fun ξ => ∑ i ∈ s, a i ξ) f x = ∑ i ∈ s, op b (a i) f x := by
  rw [← Finset.sum_fn]
  exact map_sum (opL b f x) a s

theorem op_feed_add : op b L (fun ξ => f ξ + g ξ) x = op b L f x + op b L g x :=
  map_add (opF b L x) f g

theorem op_feed_sub : op b L (fun ξ => f ξ - g ξ) x = op b L f x - op b L g x :=
  map_sub (opF b L x) f g

theorem op_feed_scale : op b L (fun ξ => r * f ξ) x = r * op b L f x :=
  map_smul (opF b L x) r f

theorem op_feed_sum (a : α → Scalar) :
    op b L (fun ξ => ∑ i ∈ s, a i ξ) x = ∑ i ∈ s, op b L (a i) x := by
  rw [← Finset.sum_fn]
  exact map_sum (opF b L x) a s

theorem op_period (v : X 4) (h : ∀ x, f (x+v) = f x) :
    op b L f (x+v) = op b L f x := by
  unfold op; simp only [add_right_comm x v, h]

end linear

@[expose] public section

/-! ## Admissible data, and mass and integral formulas -/

/-- Five derivatives, compact support. -/
structure Spool (L : Scalar) : Prop where
  smooth : ContDiff ℝ 5 L
  compact : HasCompactSupport L

/-- Multiply symbol by one coordinate. -/
def spindle (i : Fin 4) (L : Scalar) (ξ : X 4) := ξ i * L ξ

/-- Bounded continuous input. -/
structure Feed (f : Scalar) : Prop where
  cont : Continuous f
  bound : ∃ C, ∀ x, ‖f x‖ ≤ C

variable {L f : Scalar}

theorem Spool.spindle (h : Spool L) (i) : Spool (spindle i L) :=
  ⟨(contDiff_apply ℝ ℝ i).mul h.smooth, h.compact.mul_left⟩

private theorem Spool.complex (h : Spool L) :
    ContDiff ℝ 5 (fun ξ => (L ξ : ℂ)) ∧ HasCompactSupport (fun ξ => (L ξ : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp h.smooth,
    h.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

private theorem Spool.int (h : Spool L) : Integrable (fun ξ => (L ξ : ℂ)) :=
  h.complex.1.continuous.integrable_of_hasCompactSupport h.complex.2

private theorem Spool.ft (h : Spool L) : Integrable (ft (fun ξ => (L ξ : ℂ))) :=
  integrable_ft_compact h.complex.1 h.complex.2

/-- Real projection with phase and normalization. -/
def reel (b : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (cvol 4 * b))

theorem kern_eq (h : Spool L) (b : ℂ) (y : X 4) :
    kern b L y = reel b (ft (fun ξ => (L ξ : ℂ)) y) := by
  unfold kern tone ft
  have g := integrable_wave h.int (-y)
  rw [← (reel b).integral_comp_comm g, ← Hamel.integral_eq ((reel b).integrable_comp g)]
  congr 1
  funext ξ
  change _ = (cvol 4 * b * _).re
  rw [← mul_assoc, Complex.mul_re _ (L ξ : ℂ), Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem kern_integrable (h : Spool L) (b : ℂ) : Integrable (kern b L) := by
  rw [funext (kern_eq h b)]
  exact (reel b).integrable_comp h.ft

theorem kern_mass (h : Spool L) (b : ℂ) :
    (∫ y, kern b L y) = b.re * L 0 := by
  simp only [kern_eq h]
  rw [(reel b).integral_comp_comm h.ft]
  have a := congrFun (ift_ft_compact h.complex.1 h.complex.2) 0
  rw [ift_eq, neg_zero, ft_zero] at a
  change (↑(cvol 4) * b * _).re = _
  rw [mul_comm _ b, mul_assoc, ← Complex.real_smul, a, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem Feed.move (h : Feed f) (A : X 4 → X 4) (ha : Continuous A) :
    Feed (fun x => f (A x)) :=
  ⟨h.cont.comp ha, h.bound.imp fun _ h _ => h _⟩

private theorem paired (h : Spool L) (g : Feed f) (b : ℂ) :
    Integrable (fun y => kern b L y * f y) := by
  obtain ⟨C, hC⟩ := g.bound
  exact (kern_integrable h b).mul_bdd g.cont.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem op_eq (h : Spool L) (g : Feed f) (b : ℂ) (x : X 4) :
    op b L f x = ∫ y, kern b L y * f (x+y) :=
  Hamel.integral_eq (paired h (g.move _ (continuous_const.add continuous_id)) b)

theorem op_const (h : Spool L) (b : ℂ) (a : ℝ) (x : X 4) :
    op b L (fun _ => a) x = b.re * L 0 * a := by
  have c : Feed (fun _ => a) := ⟨continuous_const, _, fun _ => le_rfl⟩
  rw [op_eq h c, integral_mul_const, kern_mass h]

/-! ## Exchanging a derivative with multiplication -/

private theorem kern_der (h : Spool L) (b : ℂ) (i : Fin 4) :
    Differentiable ℝ (kern b L) ∧
    ∀ y, fderiv ℝ (kern b L) y (axis _ i) =
      -kern (b * Complex.I) (spindle i L) y := by
  have int : Integrable (fun ξ => br ξ • (L ξ : ℂ)) :=
    (continuous_br.smul h.complex.1.continuous).integrable_of_hasCompactSupport
      h.complex.2.smul_left
  have df := (contDiff_ft (n := 1) (by simpa only [pow_one] using int)).differentiable
    (by decide)
  rw [funext (kern_eq h b)]
  refine ⟨(reel b).differentiable.comp df, fun y => ?_⟩
  rw [kern_eq (h.spindle _)]
  change pd i _ y = _
  rw [pd_clm i (reel b) (df y), pd_ft _ int]
  have a : (fun ξ : X 4 => -Complex.I * ξ i * L ξ) =
      (fun ξ => -Complex.I * (spindle i L ξ : ℂ)) :=
    funext fun _ => by rw [spindle, Complex.ofReal_mul, mul_assoc]
  rw [a, ft_const_mul]
  change (↑(cvol 4)*b*_).re = -((↑(cvol 4)*(b*Complex.I)*_).re)
  simp only [neg_mul, mul_neg, Complex.neg_re, mul_assoc]

theorem op_pd (h : Spool L) (g : Feed f) (d : Differentiable ℝ f)
    (b : ℂ) (x : X 4) (i : Fin 4) (gp : Feed (pd i f)) :
    op b L (pd i f) x = op (b * Complex.I) (spindle i L) f x := by
  have c : Continuous (fun y => x+y) := continuous_const.add continuous_id
  have hs := h.spindle i
  rw [op_eq h gp, op_eq hs g]
  have u (y : X 4) : fderiv ℝ (fun v => f (x+v)) y (axis _ i) = pd i f (x+y) := by
    rw [fderiv_comp_add_left]; rfl
  obtain ⟨dK, k⟩ := kern_der h b i
  simp only [← u]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable _ _ (paired h (g.move _ c) b)
    (fun y _ => dK y) (fun y _ => (d _).comp y ((differentiableAt_const _).add differentiableAt_id))]
  · simp only [k, neg_mul, integral_neg, neg_neg]
  · simp only [k, neg_mul]
    exact (paired hs (g.move _ c) _).neg
  · simp only [u]; exact paired h (gp.move _ c) _

/-! ## Stretching -/

private theorem kern_integral (h : Spool L) (b : ℂ) (y : X 4) :
    kern b L y = ∫ ξ, tone b y ξ * L ξ := by
  unfold kern
  refine Hamel.integral_eq (Continuous.integrable_of_hasCompactSupport ?_ h.compact.mul_left)
  exact (Complex.continuous_re.comp (continuous_const.mul (continuous_wave_right _))).mul
    h.smooth.continuous

variable (A : X 4 ≃L[ℝ] X 4)

theorem Spool.move (h : Spool L) : Spool (fun ξ => L (A ξ)) :=
  ⟨h.smooth.comp A.contDiff, h.compact.comp_homeomorph A.toHomeomorph⟩

private theorem changeVol : ∃ c : ℝ, ∀ g : Scalar, c * (∫ y, g y) = ∫ v, g (A v) := by
  let B := A.toLinearEquiv
  have d : LinearMap.det B.toLinearMap ≠ 0 := by simpa using Units.ne_zero (LinearEquiv.det B)
  have m : MeasurableEmbedding B.toLinearMap := A.toHomeomorph.measurableEmbedding
  refine ⟨(ENNReal.ofReal |(LinearMap.det B.toLinearMap)⁻¹|).toReal,
    fun g => Eq.trans ?_ (m.integral_map g)⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi d, integral_smul_measure]
  rfl

theorem op_stretch (hA : ∀ u v, dotProduct (A u) v = dotProduct u (A v))
    (h : Spool L) (g : Feed f) (b : ℂ) (x : X 4) :
    op b L f x = ∫ v, kern b (fun ξ => L (A.symm ξ)) v * f (x + A v) := by
  obtain ⟨c, hc⟩ := changeVol A
  let M := fun ξ => L (A.symm ξ)
  have k (y) : kern b L y = c * kern b M (A.symm y) := by
    rw [kern_integral h, kern_integral (h.move A.symm), hc]
    simp only [tone, wave, A.symm_apply_apply, ← hA _ _, map_neg, A.apply_symm_apply]
  simp only [op_eq h g, k, mul_assoc]
  rw [integral_const_mul, hc]
  simp only [A.symm_apply_apply, M]
end

@[expose] public section
open scoped Dominance
attribute [local instance] Run.curr

/-! ## Testing an integral at a point -/

private theorem weight : Integrable (fun v : X 4 => (br v ^ 5)⁻¹) := by
  simpa only [Real.rpow_neg (br_nonneg _), Real.rpow_ofNat] using
    integrable_br (d := 4) (s := -5) (by norm_num)

private theorem test_integral :
    ∃ B : ℝ, ∀ f : Scalar, ∃ v, ‖∫ y, f y‖ ≤ B * ‖br v ^ 5 * f v‖ := by
  let m := ∫ v : X 4, (br v ^ 5)⁻¹
  have hm : 0 < m+1 := by positivity
  refine ⟨m+1, fun f => ?_⟩
  let t := ‖∫ y, f y‖
  rcases le_or_gt t 0 with h | h
  · exact ⟨0, h.trans (mul_nonneg hm.le (norm_nonneg _))⟩
  by_contra! bad
  have bd (v) : ‖f v‖ ≤ t/(m+1) * (br v ^ 5)⁻¹ := by
    have b := bad v
    change _ < t at b
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ br v ^ 5)] at b
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ hm]
    exact le_trans (le_of_eq (by ac_rfl)) b.le
  have a := norm_integral_le_of_norm_le (weight.const_mul (t/(m+1)))
    (Filter.Eventually.of_forall bd)
  rw [integral_const_mul] at a
  change t ≤ t/(m+1)*m at a
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at a
  linarith only [a, h]

variable [Run]

private theorem extract_integral (f : ℋ Scalar) :
    ∃ v : ℋ (X 4), N.g.Dom (∫ y, f y) ‖br v ^ 5 * f v‖ := by
  obtain ⟨B, hB⟩ := test_integral
  let v : ℋ (X 4) := (hB f).choose
  have a : Ev (‖∫ y, f y‖ ≤ B*‖br v ^ 5 * f v‖) := Ev.all (hB f).choose_spec
  exact ⟨v, by dominance only [a]⟩

variable {f : ℋ Scalar}

theorem integral_bound (h : ∀ v : ℋ (X 4), Bound (br v ^ 5 * f v)) :
    Bound (∫ y, f y) := by
  obtain ⟨v, a⟩ := extract_integral f
  dominance! only [a, h v]

theorem integral_tiny (h : ∀ v : ℋ (X 4), Tiny (br v ^ 5 * f v)) :
    Tiny (∫ y, f y) := by
  obtain ⟨v, a⟩ := extract_integral f
  dominance! only [a, h v]

theorem integral_osc [GaugeLine] {g : ℋ (I → Scalar)}
    (d : ∀ t : ℋ I, Ev (Integrable (g t)))
    (h : ∀ v : ℋ (X 4), Osc (fun t => br v ^ 5 * g t v)) :
    Osc (fun t => ∫ y, g t y) := by
  refine ⟨fun t => integral_bound fun v => (h v).mild t, ?_⟩
  have b : Tiny (∫ v, GaugeLine.q.mean (fun t => g t v)) := by
    refine integral_tiny (fun v => (h v).cancel.congr (Ev.all ?_))
    intro
    simp only [Quad.mean, smul_eq_mul, ← Finset.mul_sum]
    ac_rfl
  refine b.congr ?_
  have D : Ev (∀ t, Integrable (g t) volume) := by rw [Ev.forall_iff]; exact d
  evt [D] with d
  simp only [Quad.mean, integral_smul, integral_finsetSum _ (fun _ _ => d _)]

/-! ## Dyadic setting

A frequency scale P and angular width r. A self-adjoint stretch sends
normalized physical space to physical space, so kernel averaging takes
place at shifts A v.
-/

class Rack where
  P : ℋ ℝ
  width : ℋ ℝ
  A : ℋ (X 4 ≃L[ℝ] X 4)
  ppos : Ev (0 < P)
  wpos : Ev (0 < width)
  plo : N.Lo 0.4 P
  phi : N.Bd 2.2 P
  narrow : Bound width
  wide : N.g.Dom width⁻¹ (P ^ (0.4:ℝ))
  forward : N.g.Dom A.toContinuousLinearMap (P * width)⁻¹
  inverse : N.g.Dom A.symm.toContinuousLinearMap P
  self_adjoint : Ev (∀ u v, dotProduct (A u) v = dotProduct u (A v))

variable [Rack]
open Rack

theorem width_lo : N.Lo (-0.88) width := by dominance only [wpos, ppos, wide, phi]

theorem freq_width : N.g.Dom width⁻¹ P := by dominance only [ppos, wide, plo]

theorem width_gain : Tiny (P*width)⁻¹ := by dominance only [ppos, wide, plo]

theorem shift_dom (v : ℋ (X 4)) :
    N.g.Dom (A v) ((P * width)⁻¹ * ‖v‖) := forward.eval .self_norm

theorem shift_tiny {v : ℋ (X 4)} (h : Bound v) : Tiny (A v) := by
  dominance only [shift_dom v, width_gain, h]

/-- Derivative costs on W. -/
def cost : ℋ (Stem → ℝ) := Sum.elim (fun _ => 1) (fun _ => width⁻¹)

theorem cost_pos (i : Stem) : Ev (0 < cost i) := by
  cases i
  · exact Ev.all zero_lt_one
  · exact wpos.mono inv_pos.mpr

theorem cost_le (j : Stem) : N.g.Dom (cost j) width⁻¹ := by
  cases j
  · change N.g.Dom (1 : ℋ ℝ) _
    dominance only [narrow, wpos]
  · exact .refl

open Ride Filter

variable [Ride]

/-! ## Normalized symbols -/

abbrev Web := W → X 4 → ℝ

def stretched [Cur] (L : Web) (q : W × X 4) := L q.1 (A.symm q.2)

/-- A normalized symbol at a dyadic pair. -/
structure Weave (L : ℋ Web) : Prop where
  inside {x : ℋ W} {v : ℋ (X 4)} : Beach x → Bound v →
    N.g.Sym ⊤ (stretched L) (x, v) (Sum.elim cost (fun _ => 1)) 1
  outside {x : ℋ W} {v : ℋ (X 4)} : Beach x → ¬Bound v →
    Ev (stretched L (x, v) = 0)

variable {x : ℋ W} {v : ℋ (X 4)} {L : ℋ Web}

theorem Weave.support (h : Weave L) (hx : Beach x) :
    ∃ B : ℋ ℝ, Bound B ∧ Ev (1 ≤ B ∧ ∀ᶠ y in nhds x,
      ∀ v, stretched L (y, v) ≠ 0 → ‖v‖ ≤ B) := by
  have a (q : ℋ (W × X 4)) (hq : Ev (q.1 ∈ Metric.ball x N.val⁻¹ ∧ stretched L q ≠ 0)) :
      N.g.Dom q.2 1 := by
    rw [← Scale.Bd.zero_iff]
    by_contra b
    exact Ev.not_iff.mp (hq.mono And.right) (h.outside (hx.near (hq.mono And.left)) b)
  obtain ⟨B, hB, u⟩ := Gauge.Dom.uniform (x := fun q : W × X 4 => q.2)
    (a := fun _ => 1) (p := fun q => q.1 ∈ Metric.ball x N.val⁻¹ ∧ stretched L q ≠ 0) a
  refine ⟨B, Scale.Bd.zero_iff.mpr hB, ?_⟩
  evt [u]
  refine ⟨u.1, Eventually.mono (Metric.ball_mem_nhds _ (inv_pos.mpr N.pos)) fun y hy v hv => ?_⟩
  simpa only [abs_one, mul_one] using u.2 (y, v) ⟨hy, hv⟩

theorem Weave.off (h : Weave L) (hx : Beach x) (hv : ¬Bound v) :
    Ev (stretched L =ᶠ[nhds (x, v)] (fun _ => 0)) := by
  obtain ⟨B, hB, u⟩ := h.support hx
  have a : Ev (B < ‖v‖) := by dominance only [hv, hB]
  evt [u, a]
  filter_upwards [continuousAt_fst.eventually u.2,
    continuousAt_snd.norm.eventually (lt_mem_nhds a)] with y h k
  by_contra e
  exact (h y.2 e).not_gt k

theorem Weave.sym (h : Weave L) (hx : Beach x) (v : ℋ (X 4)) :
    N.g.Sym ⊤ (stretched L) (x, v) (Sum.elim cost (fun _ => 1)) 1 := by
  by_cases hv : Bound v
  · exact h.inside hx hv
  exact Gauge.Sym.zero.congr (h.off hx hv)

def stretchedAt [Cur] (L : Web) (x : W) : Scalar := fun v => stretched L (x, v)

private theorem Weave.reg (h : Weave L) (hx : Beach x) (n : ℕ) :
    Ev (∀ v, CAt n (stretched L) (x, v)) :=
  Ev.forall_iff.mpr fun v => (h.sym hx v).uc n le_top

theorem Weave.spool' (h : Weave L) (hx : Beach x) :
    Ev (Spool (stretchedAt L x)) := by
  obtain ⟨B, _, u⟩ := h.support hx
  evt [h.reg hx 5, u] with d u
  refine ⟨contDiff_iff_contDiffAt.mpr (fun v =>
    (d v).comp v (contDiffAt_const.prodMk contDiffAt_id)), ?_⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X 4) B)
    (fun v hv => by simpa only [Metric.mem_closedBall, dist_zero_right] using u.2.self_of_nhds v hv)

theorem Weave.spool (h : Weave L) (hx : Beach x) :
    Ev (Spool (L x)) := by
  evt [h.spool' hx] with g
  simpa only [stretchedAt, stretched, A.symm_apply_apply] using g.move A

/-- The real kernel after linear change of variables. -/
def foam (b : ℂ) [Cur] (L : Web) (v : X 4) (x : W) :=
  kern b (stretchedAt L x) v

private def dyed [Cur] (L : Web) (q : W × X 4) : ℂ := stretched L q

private theorem dyed_sym (h : Weave L) (hx : Beach x) (v : ℋ (X 4)) :
    N.g.Sym ⊤ (dyed L) (x, v) (Sum.elim cost (fun _ => 1)) 1 :=
  (h.sym hx v).clm Complex.ofRealCLM

theorem foam_sym (h : Weave L) (hx : Beach x) (b : ℂ) (v : ℋ (X 4)) (n : ℕ) :
    N.g.Sym ⊤ (foam b L v) x cost (br v ^ n)⁻¹ := by
  obtain ⟨B, hB, u⟩ := h.support hx
  let w : ℋ (X 4) := fun _ => B
  have B₁ : Ev (1 ≤ B) := u.mono And.left
  have g := sym_param_ft (G := N.g) (m := ⊤) (p := x) (f := dyed L) w 1
    (B₁.mono fun h _ => one_pos.trans_le h) (Ev.all fun _ => one_pos)
    (fun i => by
      simp only [w, Pi.one_apply, mul_one]; dominance only [B₁])
    (by
      evt [u]
      refine u.2.mono fun _ h v hv i => (norm_le_pi_norm v i).trans (h v ?_)
      exact Complex.ofReal_ne_zero.mp hv)
    (dyed_sym h hx) v n
  simp only [div_one] at g
  refine (((g.curryLeft (fun _ _ => trivial)).clm (reel b)).mono ?_).congr ?_
  · simp only [w, Finset.prod_const]; dominance only [hB]
  · exact (hx.nhds fun _ hy => h.spool' hy).mono fun t =>
      t.mono fun _ s => kern_eq s b v

theorem foam_val (h : Weave L) (hx : Beach x) (b : ℂ) (v : ℋ (X 4)) (n : ℕ) :
    Bound (br v ^ n * foam b L v x) := by
  dominance only [(foam_sym h hx b v n).val]

/-- Symbol of parameter derivative, normalized by cost. -/
def tilt (i : Stem) [Cur] (L : Web) : Web :=
  fun x ξ => (cost i)⁻¹ * pd i (fun y => L y ξ) x

theorem Weave.tilted (h : Weave L) (i : Stem) : Weave (tilt i L) := by
  refine ⟨fun {x v} hx _ => ?_, fun {x v} hx hv => ?_⟩
  · have g := h.sym hx v
    refine (((Gauge.Sym.const (a := (cost i)⁻¹) .refl).mul (g.pd (.inl i) le_top)).mono ?_).congr ?_
    · simp only [Sum.elim_inl]; dominance only
    · evt [g.uc 1 le_top] with d
      refine d.ev_nat.mono ?_
      rintro ⟨y, v⟩ d
      dsimp only; rw [pd_inl _ d.diff1]; rfl
  · evt [h.off hx hv] with k
    have a : (fun y => stretched L (y, v)) =ᶠ[nhds x] (fun _ => 0) :=
      (continuousAt_id.prodMk_nhds continuousAt_const).eventually k
    change _ * pd i (fun y => stretched L (y, v)) x = _
    rw [pd_congr i a]
    simp

omit [Run] [Rack] [Ride] in
private theorem intJet_pd {F : W → Scalar} {x : W} (i : Stem)
    (h : IntJet 1 volume F x) :
    pd i (fun x => ∫ v, F x v) x = ∫ v, pd i (fun x => F x v) x := by
  simpa only [pds_cons, pds_nil] using h.pds [i] le_rfl

theorem foam_pd (h : Weave L) (hx : Beach x) (b : ℂ) (i : Stem) :
    Ev (∀ v, pd i (foam b L v) x = cost i * foam b (tilt i L) v x) := by
  obtain ⟨B, _, u⟩ := h.support hx
  evt [u, h.reg hx 1, hx.nhds (q := fun y => Spool (stretchedAt L y)) (fun _ hy => h.spool' hy),
    (h.tilted i).spool' hx, cost_pos i] with u d s t c
  intro v
  have j : IntJet 1 volume (fun y ξ => tone b v ξ * stretched L (y, ξ)) x :=
    intJet_compact_support (isCompact_closedBall (0:X 4) B)
      (fun ξ _ => by
        have a : CAt 1 (fun p : W × X 4 => tone b v p.2) (x, ξ) :=
          Complex.reCLM.contDiff.contDiffAt.comp _
            (contDiffAt_const.mul (contDiffAt_wave contDiffAt_const contDiffAt_snd))
        exact a.mul (d ξ))
      (u.2.mono fun _ u ξ h => by
        simpa only [Metric.mem_closedBall, dist_zero_right] using u ξ (right_ne_zero_of_mul h))
  have e : foam b L v =ᶠ[nhds x] (fun y => ∫ ξ, tone b v ξ * stretched L (y, ξ)) :=
    s.mono fun _ s => kern_integral s b v
  rw [pd_congr _ e, intJet_pd _ j, foam, kern_integral t, ←integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  change pd i _ x = cost i * (tone b v ξ *
    ((cost i)⁻¹ * pd i (fun y => stretched L (y, ξ)) x))
  rw [pd_scale, mul_left_comm (cost i), mul_inv_cancel_left₀ c.ne']

/-! ## Action on fields -/

/-- The multiplier evaluated at phase-space-dependent symbol. -/
def castoff (b : ℂ) (L : Web) (f : Scalar) (x : W) := op b (L x) f x.1

/-- A field with global symbol estimates. -/
def Fabric (k : ℕ∞) (f : ℋ Scalar) (s : ℋ ℝ) :=
  ∀ y : ℋ (X 4), N.g.Sym k f y (fun _ => N.val) s

variable {k l : ℕ∞} {s r : ℋ ℝ} {f : ℋ Scalar}

namespace Fabric
omit [Ride] [Rack]

theorem lower (h : Fabric k f s) (e : l ≤ k) : Fabric l f s :=
  fun y => (h y).lower e

theorem mono (h : Fabric k f s) (e : N.g.Dom s r) : Fabric k f r :=
  fun y => (h y).mono e

theorem pd (h : Fabric k f s) (i) (e : l+1 ≤ k) : Fabric l (pd i f) (s*N.val) :=
  fun y => (h y).pd i e

theorem feed (h : Fabric k f s) : Ev (Feed f) := by
  obtain ⟨B, _, u⟩ := Gauge.Dom.uniform (x := f) (a := fun _ => s) (p := fun _ => True)
    fun i _ => (h i).val
  have d : Ev (∀ y, CAt 0 f y) := by
    rw [Ev.forall_iff]
    exact fun y => (h y).uc 0 (by simp)
  evt [d, u]
  exact ⟨continuous_iff_continuousAt.mpr fun y => (d y).continuousAt,
    B*|s|, fun y => u.2 y trivial⟩

theorem differentiable (h : Fabric k f s) (hk : 1 ≤ k) : Ev (Differentiable ℝ f) := by
  simp only [Differentiable, Ev.forall_iff]
  exact fun y => (h y).uc.diff hk

end Fabric

/-- Integrand in the stretched formula. -/
def reeds (b : ℂ) [Cur] (L : Web) (f : Scalar) (x : W) (v : X 4) :=
  foam b L v x * f (x.1 + A v)

theorem castoff_eq (h : Weave L) (g : Fabric k f s) (hx : Beach x) (b : ℂ) :
    Ev (castoff b L f x = ∫ v, reeds b L f x v) := by
  evt [h.spool hx, g.feed, self_adjoint] with h g a
  exact op_stretch _ a h g _ _

private theorem castoff_near (h : Weave L) (g : Fabric k f s) (hx : Beach x) (b : ℂ) :
    Ev (castoff b L f =ᶠ[nhds x] (fun y => ∫ v, reeds b L f y v)) :=
  hx.nhds fun _ hy => castoff_eq h g hy b

theorem reeds_int (h : Weave L) (g : Fabric k f s) (hx : Beach x) (b : ℂ) :
    Ev (Integrable (reeds b L f x)) := by
  evt [h.spool' hx, g.feed] with h g
  exact paired h (g.move _ (continuous_const.add A.continuous)) b

private theorem reeds_sym (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (v : ℋ (X 4)) :
    N.g.Sym k (fun y => reeds b L f y v) x (fun _ => N.val) ((br v ^ 5)⁻¹ * s) := by
  have a := (foam_sym h hx b v 5).lower (le_top (a := k))
  refine ((a.cost (fun i => (cost_le i).trans (show N.g.Dom width⁻¹ N.val by
    dominance only [width_lo]))).mul ?_)
  have j := (g (x.1 + A v)).translate
  exact (j.liftLeft (y := x.2) (d := fun _ => N.val)).cost (by rintro (i|i) <;> exact .refl)

/-- Differentiation under the integral. Use an integrable weight and the
symbol estimate on the integrand for domination (uniform on a small ball). -/
private theorem reeds_jet (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (n : ℕ) (hn : n ≤ k) :
    Ev (IntJet n volume (reeds b L f) x) := by
  refine Gauge.intJet_uniform (p := fun _ => True) (a := fun v => (br v ^ 5)⁻¹ * s)
    (Ev.all (Metric.ball_mem_nhds _ (inv_pos.mpr N.pos))) ?_
    (Ev.all (.of_forall fun _ => trivial)) (Ev.all (weight.mul_const s))
    (fun _ hy v _ => reeds_sym h g (hx.near hy) b v) n hn
  simp only [Ev.forall_iff, Ev.imp_iff]
  exact fun _ hy => (reeds_int h g (hx.near hy) b).mono fun h => h.aestronglyMeasurable

theorem castoff_reg (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (n : ℕ) (hn : n ≤ k) :
    Ev (CAt n (castoff b L f) x) := by
  evt [castoff_near h g hx b, reeds_jet h g hx b n hn] with a j
  exact j.reg.congr_of_eventuallyEq a

/-- Horizontal derivatives; extend by zero vertically. -/
def drip (i : Stem) (f : Scalar) : Scalar :=
  Sum.elim (fun j => pd j f) (fun _ _ => 0) i

omit [Ride] [Rack] in
theorem Fabric.shift (g : Fabric k f s) (i : Stem) (hl : l+1 ≤ k) :
    Fabric l (drip i f) (s*N.val) := by
  cases i
  · exact g.pd _ hl
  · exact fun _ => Gauge.Sym.zero

omit [Run] [Ride] [Rack] in
theorem pd_drip (i : Stem) (f : Scalar) (x : W) :
    pd i (fun y => f y.1) x = drip i f x.1 := by
  rcases i with i|i
  · exact pd_x ..
  · exact pd_p ..

omit [Run] [Ride] [Rack] in
private theorem pd_pick (i : Stem) (f : Scalar) (w : X 4) (x : W) :
    pd i (fun y => f (y.1 + w)) x = drip i f (x.1 + w) := by
  rw [pd_drip i (fun y => f (y+w))]
  rcases i with i|i
  · exact pd_shift ..
  · rfl

private theorem reeds_pd (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (hk : 1 ≤ k) (i : Stem) :
    Ev (∀ v, pd i (fun y => reeds b L f y v) x =
      cost i * reeds b (tilt i L) f x v + reeds b L (drip i f) x v) := by
  rw [Ev.forall_iff]; intro v
  evt [(foam_sym h hx b v 0).uc.diff le_top, g.differentiable hk, foam_pd h hx b i]
    with d df p
  have a : DifferentiableAt ℝ (fun y : W => f (y.1+A v)) x :=
    (df _).comp _ (differentiableAt_fst.add_const _)
  unfold reeds
  rw [pd_mul _ d a, pd_pick, p v, mul_assoc]

theorem castoff_pd (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (hk : 1 ≤ k) (i : Stem) :
    Ev (pd i (castoff b L f) x =
      cost i * castoff b (tilt i L) f x + castoff b L (drip i f) x) := by
  have g' := g.shift i (l := 0) (by simpa using hk)
  have h' := h.tilted i
  evt [castoff_near h g hx b, castoff_eq h' g hx b, castoff_eq h g' hx b,
      reeds_jet h g hx b 1 hk, reeds_pd h g hx b hk i,
      reeds_int h' g hx b, reeds_int h g' hx b]
    with a b₁ b₂ j p i₁ i₂
  rw [pd_congr _ a, intJet_pd _ j, b₁, b₂, ←integral_const_mul, ←integral_add (i₁.const_mul _) i₂]
  exact integral_congr_ae (.of_forall p)

/-- Frequency multiplier (normalized). -/
def teeth (i : Fin 4) [Cur] (L : Web) : Web := fun y ξ =>
  (P⁻¹ * ξ i) * L y ξ

omit [Ride] in
theorem stretch_sym (x : ℋ W) (hv : Bound v) :
    N.g.Sym ⊤ (fun q : W × X 4 => A.symm q.2) (x, v) (Sum.elim cost (fun _ => 1)) P := by
  have h : N.g.Sym ⊤ (fun v => v) v (fun _ => 1) 1 := Gauge.Drift.id.sym (Scale.Bd.zero_iff.mp hv)
  exact ((h.map inverse).mono (by dominance only)).liftRight

theorem Weave.toothed (h : Weave L) (i) : Weave (teeth i L) := by
  refine ⟨fun {x v} hx hv => ?_, fun hx hv => (h.outside hx hv).mono fun e => ?_⟩
  · have g := (stretch_sym x hv).apply i
    exact (((Gauge.Sym.const (a := P⁻¹) .refl).mul g).mul (h.inside hx hv)).mono
      (by dominance only)
  · change _ * stretched L _ = _
    rw [e, mul_zero]

theorem exchange (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (hk : 1 ≤ k) (i : Fin 4) :
    Ev (castoff b L (pd i f) x =
      P * castoff (b * Complex.I) (teeth i L) f x) := by
  evt [h.spool hx, g.feed, g.differentiable hk, (g.pd i (l := 0) (by simpa using hk)).feed, ppos]
    with h a d m p
  unfold castoff
  rw [op_pd h a d _ _ _ m, ← op_scale]
  congr 2
  funext
  rw [spindle, teeth, mul_assoc _ _ (L _ _), mul_inv_cancel_left₀ p.ne']

theorem castoff_left (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (hk : 1 ≤ k) (i : Fin 4) :
    Ev (pd (.inl i) (castoff b L f) x =
      castoff b (tilt (.inl i) L) f x + castoff b L (pd i f) x) := by
  simpa only [cost, Sum.elim_inl, drip, one_mul] using castoff_pd h g hx b hk (.inl i)

theorem castoff_right (h : Weave L) (g : Fabric k f s) (hx : Beach x)
    (b : ℂ) (hk : 1 ≤ k) (i : Fin 3) :
    Ev (pd (.inr i) (castoff b L f) x =
      width⁻¹ * castoff b (tilt (.inr i) L) f x) := by
  evt [castoff_pd h g hx b hk (.inr i)] with e
  have : castoff b L (drip (.inr i) f) x = 0 := map_zero (opF b (L x) x.1)
  rw [e, this, add_zero]; rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
