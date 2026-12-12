module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Budget
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Cone
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Transform
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Strip
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

private lemma continuous_major : Continuous (major p) := by
  unfold major wall
  fun_prop

private lemma major_smul (r : ℝ) (hr : 0 < r) (P : Plane) :
    major p (r • P) = r * major p P := by
  simp only [major, wall, PiLp.smul_apply, smul_eq_mul,
    mul_max_of_nonneg _ _ hr.le, mul_sub, mul_zero]
  rw [mul_left_comm (-p.W), mul_left_comm (2 * p.c)]

private def cone : Set Plane := {P | 0 < P 0} ∩ {P | P 0 < P 1}
private def mirrorTerm := cone.indicator (fun P => P 1 - P 0)
private def vert : Set Plane := {P | |P 0| ≤ 2 / p.W}
private def diag : Set Plane := {P | |P 0 - P 1| ≤ 2 * p.c}

private lemma strip_est {P : Plane} (hP : ‖P‖ = 1) :
    major p P ≤ mirrorTerm P + ((vert p).indicator (fun _ => 2) P +
      (diag p).indicator (fun _ => 2 * p.c) P) := by
  have hs := abs_le.mp ((P.norm_apply_le 0).trans_eq hP)
  have hr := abs_le.mp ((P.norm_apply_le 1).trans_eq hP)
  have hm : 0 ≤ mirrorTerm P :=
    Set.indicator_nonneg (fun _ h => sub_nonneg.mpr h.2.le) _
  have hm' (h : 0 < P 0) : P 1 - P 0 ≤ mirrorTerm P := by
    rcases le_or_gt (P 1) (P 0) with e | e
    · exact le_trans (sub_nonpos.mpr e) hm
    · rw [mirrorTerm, Set.indicator_of_mem (show P ∈ cone from ⟨h, e⟩)]
  have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
  have hv : 0 ≤ (vert p).indicator (fun _ => (2 : ℝ)) P :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hd : 0 ≤ (diag p).indicator (fun _ => 2 * p.c) P :=
    Set.indicator_nonneg (fun _ _ => hc) _
  refine max_le ?_ (max_le ?_ (add_nonneg hm (add_nonneg hv hd)))
  · -- Exceeding mirror with the first term forces the vertical strip.
    rcases le_or_gt (P 1 - P 0 - wall p P) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hw := wall_nonneg p (P := P)
    have hx : P ∈ vert p := by
      have hn : P 0 ≤ 0 := le_of_not_gt fun he =>
        h.not_ge ((sub_le_self _ hw).trans (hm' he))
      rw [vert, Set.mem_ofPred, abs_of_nonpos hn, le_div_iff₀ p.W_pos]
      have : -p.W * P 0 ≤ wall p P := le_max_left _ _
      linarith only [this, h, hm, hr.2, hs.1]
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hr.2, hs.1, hw, hd]
  · -- Likewise for the diagonal.
    rcases le_or_gt (2 * p.c * P 0 - max (P 0 - P 1) 0) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hn := le_max_right (P 0 - P 1) 0
    have hb := mul_le_of_le_one_right hc hs.2
    have hx : P ∈ diag p := by
      have hs0 : 0 < P 0 := pos_of_mul_pos_right (by linarith only [h, hm, hn]) hc
      rw [diag, Set.mem_ofPred]
      exact abs_le.mpr ⟨by linarith only [h, hb, hn, hm' hs0],
        by linarith only [h, hb, hm, le_max_left (P 0 - P 1) 0]⟩
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hb, hn, hv]

private lemma major_est :
    (∫ P, major p P ∂angular) ≤ coneIntegral + (16 / p.W + 16 * p.c ^ 2) := by
  have mv : MeasurableSet (vert p) := measurableSet_le (by fun_prop) measurable_const
  have md : MeasurableSet (diag p) := measurableSet_le (by fun_prop) measurable_const
  have mc : MeasurableSet cone := (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have im : Integrable mirrorTerm angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator mc
  have iv := (integrable_const (μ := angular) (2 : ℝ)).indicator mv
  have idg := (integrable_const (μ := angular) (2 * p.c)).indicator md
  refine (integral_mono_ae (continuous_major p).integrable_angular
    (im.add (iv.add idg)) (ae_norm_angular.mono fun _ h => strip_est p h)).trans ?_
  rw [integral_add' im (iv.add idg), integral_add' iv idg, mirrorTerm,
    integral_indicator mc, integral_indicator mv, integral_indicator md,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have hw := p.W_pos
    have : angular.real (vert p) ≤ 4 * (2 / p.W) := by
      simpa [vert] using angular_real_strip_le (v := axis) (by simp)
        (a := 2 / p.W) (by positivity)
    rw [div_eq_mul_inv] at this ⊢
    linarith only [this]
  · have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
    have : angular.real (diag p) ≤ 4 * (2 * p.c) := by
      let v : Plane := !₂[1, -1]
      have hv : 1 ≤ ‖v‖ := by simpa [v] using v.norm_apply_le 0
      simpa [diag, plane_inner, v, sub_eq_add_neg] using angular_real_strip_le hv hc
    linarith only [mul_le_mul_of_nonneg_right this hc]

/-! ## Cancellation and gain -/

public lemma measurable_yWall : Measurable (yWall p) := by
  unfold yWall
  fun_prop

private lemma measurable_reclaim : Measurable (reclaim p) := by
  apply Continuous.measurable
  unfold reclaim baseline
  fun_prop

private lemma continuous_rho : Continuous (rho p) := by
  unfold rho
  fun_prop

private lemma measurable_target : MeasurableSet (target p) :=
  ((continuous_rho p).measurable measurableSet_Icc).inter measurableSet_aperture

public lemma measurable_depth : Measurable (depth p) :=
  .add (.add (by unfold wall; fun_prop) (measurable_reclaim p))
    (.indicator (by fun_prop) (measurable_target p))

open Reflection.Mirror in
private lemma cancellation :
    (∫ P in shell p, reclaim p P ∂radial) = ∫ P, bill p P ∂radial := by
  have h := kpos p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun P hn =>
    by_contradiction fun ne => hn (reclaim_support p ne)),
    ← integral_rescale_radial (bill p) h, ← integral_comp_radial
      (fun x => p.k * bill p ((p.k : ℝ)⁻¹ • x)) reflY]
  refine integral_congr_ae (.of_forall fun P => ?_)
  simp only [bill, seed, yWall, PiLp.smul_apply, reflY_zero, reflY_one, smul_eq_mul,
    mul_max_of_nonneg _ _ h.le, mul_sub, mul_add, mul_zero, mul_inv_cancel_left₀ h.ne']
  rw [mul_left_comm (p.k : ℝ) (-p.T), mul_inv_cancel_left₀ h.ne',
    reclaim, baseline, div_eq_inv_mul, mul_comm p.c (p.k : ℝ), mul_assoc,
    neg_mul, sub_neg_eq_add, add_comm (-(p.T * _))]
  simp only [sub_eq_add_neg]

private def slope : ℝ :=
  beta p * (Real.log (q - 2 * p.eta) - Real.log (1 + 2 * p.eta))

private lemma rho_zero {P : Plane} (h : rho p P ≤ 0) : P = 0 :=
  by_contradiction fun ne => (rho_pos p ne).not_ge h

private lemma gain_integral :
    IntegrableOn (gain p) (shell p) radial ∧
    (∫ P in shell p, gain p P ∂radial) = p.c * p.sigma * (apertureMass * slope p) := by
  have ma := measurableSet_aperture
  let f := aperture.indicator (fun P => p.c * p.sigma * beta p * P 0)
  have gain_eq : gain p = (rho p ⁻¹' band p).indicator f :=
    (Set.indicator_indicator ..).symm
  have mf : Measurable f := .indicator (by fun_prop) ma
  have ii : Integrable f angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator ma
  have hh (r : ℝ) (hr : 0 < r) (P : Plane) : f (r • P) = r * f P := by
    classical
    have hap : r • P ∈ aperture ↔ P ∈ aperture := by
      simp only [aperture, Set.mem_ofPred, PiLp.smul_apply, smul_eq_mul]
      rw [mul_pos_iff_of_pos_left hr, mul_left_comm 2, mul_left_comm 3,
        mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
    simp [f, Set.indicator_apply, hap, mul_ite, mul_left_comm r]
  have hz (P : Plane) (h : rho p P ≤ 0) : f P = 0 := by
    rw [rho_zero p h]
    exact Set.indicator_of_notMem (fun h => (lt_irrefl 0) h.1) _
  have ms : MeasurableSet (rho p ⁻¹' band p) := (continuous_rho p).measurable measurableSet_Icc
  obtain ⟨hi, he⟩ := shell_integral_of_integrable (by linarith [p.eta_pos]) (endpoints p)
    (continuous_rho p).measurable mf ii (fun r hr => rho_smul p r hr.le) hh hz
  rw [gain_eq]
  constructor
  · exact ((integrable_indicator_iff ms).mpr hi).integrableOn
  · rw [setIntegral_indicator ms, shell, Set.inter_eq_right.mpr
      (Set.preimage_mono (band_subset p)), band, he]
    unfold f slope apertureMass
    rw [integral_indicator ma, integral_const_mul]
    ring

/-! ## Combining -/

/-- Bound for conditioning cost increment, per lane. -/
@[expose] public def charge : ℝ := ∫ P, bill p P ∂radial

/-- Allowance per lane for completion to an exact copy. Like `charge` this matches
the integrals (ordinary Lean Bochner integrals) in the probe-rule hypotheses.
Here we only need an upper bound, so e.g. won't repeat an integrability
check for the completion deficit itself; note it's nonnegative measurable
and we give an integrable majorant. -/
@[expose] public def finish : ℝ := ∫ P in shell p, deficit p P ∂radial

private lemma account :
    finish p ≤ Real.log q * (coneIntegral + (16 / p.W + 16 * p.c ^ 2)) -
      (charge p + p.c * p.sigma * (apertureMass * slope p)) := by
  have hz (P : Plane) (h : rho p P ≤ 0) : major p P = 0 := by
    rw [rho_zero p h]
    simp [major, wall]
  obtain ⟨im, hm⟩ := shell_integral zero_lt_one (qone p)
    (continuous_rho p) (continuous_major p) (fun r hr => rho_smul p r hr.le) (major_smul p) hz
  change Integrable (major p) (radial.restrict (shell p)) at im
  obtain ⟨ig, hg⟩ := gain_integral p
  have ir : Integrable (reclaim p) (radial.restrict (shell p)) :=
    im.mono_nonneg (measurable_reclaim p).aestronglyMeasurable
      (.of_forall fun _ => reclaim_nonneg p)
      (.of_forall fun _ => (le_add_of_nonneg_right (gain_nonneg p)).trans (reclaim_gain_le p))
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (im.sub (ir.add ig)) (.of_forall (deficit_le p))).trans ?_
  rw [integral_sub' im (ir.add ig), integral_add' ir ig, cancellation p, hg, shell, hm,
    Real.log_one, sub_zero]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (major_est p) (Real.log_nonneg (qone p))) le_rfl

/-! ## Price secant -/

private lemma slope_est (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    Real.log q - slope p ≤ p.B⁻¹ / 4 := by
  -- Trimming losses for the log integral.
  have e := endpoints p
  have he := p.eta_pos
  have hp : 0 < (q : ℝ) - 2 * p.eta := by linarith
  have h₁ : Real.log q - Real.log (q - 2 * p.eta) ≤ 2 * p.eta := by
    have hq : 0 < (q : ℝ) := by linarith
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  have h₂ : Real.log (1 + 2 * p.eta) ≤ 2 * p.eta := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * p.eta by positivity)
  calc
    _ = 3 * q * p.eta * Real.log q + beta p *
        (Real.log q - Real.log (q - 2 * p.eta) + Real.log (1 + 2 * p.eta)) := by
      unfold slope beta; ring
    _ ≤ 3 * q * p.eta * Real.log q + 1 * (4 * p.eta) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith) (beta_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (beta_le p) (by positivity)))
    _ ≤ _ := by pulse_bound p [hB]

private lemma strip_cost :
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + (p.B ^ 110)⁻¹ ≤
      p.c * p.sigma * (p.B⁻¹ / 4) := by
  pulse_bound p

private def linearGain := apertureMass * Real.log q - p.B⁻¹ / 2

private lemma offset (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    charge p + (p.c * (1 + p.sigma) - p.c) * linearGain p + finish p ≤
      Real.log q * coneIntegral - (p.B ^ 110)⁻¹ := by
  have h : apertureMass * (Real.log q - slope p) ≤ p.B⁻¹ / 4 :=
    (mul_le_mul_of_nonneg_left (slope_est p hB) apertureMass_pos.le).trans
      (mul_le_of_le_one_left (by have := p.B_pos; positivity) apertureMass_le_one)
  unfold linearGain
  linear_combination account p + strip_cost p +
    mul_le_mul_of_nonneg_left h (mul_pos p.c_pos p.sigma_pos).le

private lemma output {τ : ℝ} (ht : τ ≤ 1) :
    τ * apertureMass * Real.log q - p.B⁻¹ ≤ (τ - p.c) * linearGain p := by
  have h : p.c * apertureMass * Real.log q ≤ p.B⁻¹ / 2 := by
    pulse_bound p [apertureMass_pos, apertureMass_le_one]
  unfold linearGain
  have := p.B_pos
  linear_combination h +
    mul_le_mul_of_nonneg_right (le_trans (sub_le_self τ p.c_pos.le) ht)
      (show 0 ≤ p.B⁻¹ / 2 by positivity)

private lemma extrapolate {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {a b t k m : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (hu : E a ≤ k) (hl : k + (b - a) * m ≤ E b) :
    k + (t - a) * m ≤ E t := by
  have h : m ≤ (E b - E a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have h' := (le_div_iff₀ (sub_pos.mpr hbt)).mp (h.trans
    (hc.slope_mono_adjacent ha ((ha.trans hab).trans hbt) hab hbt))
  linarith

public lemma price_secant (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B)
    {τ : ℝ} (ht : p.B⁻¹ ≤ τ) (ht' : τ ≤ 1)
    {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {n : ℕ} {read : ℝ}
    (hu : E p.c ≤ n * charge p)
    (hl : n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
      E (p.c * (1 + p.sigma)) + n * finish p)
    (he : E τ ≤ read + n * charge p) :
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤ read := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : p.c < p.c * (1 + p.sigma) := lt_mul_of_one_lt_right p.c_pos
    (lt_add_of_pos_right _ p.sigma_pos)
  have hbt : p.c * (1 + p.sigma) < τ := by pulse_bound p [ht]
  have hex : n * charge p + (τ - p.c) * (n * linearGain p) ≤ E τ := by
    apply extrapolate hc p.c_pos hb hbt hu
    linear_combination hl + mul_le_mul_of_nonneg_left (offset p hB) hn
  linear_combination hex + he + mul_le_mul_of_nonneg_left (output p ht') hn

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
