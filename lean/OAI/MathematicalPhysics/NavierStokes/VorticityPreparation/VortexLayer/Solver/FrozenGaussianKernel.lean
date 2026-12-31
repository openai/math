module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Solver.ApproximateSolver
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.Analysis.Calculus.JointSpatial.Calculus
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Frozen Gaussian kernel for the vertical parametrix

We follow the Gaussian parametrix in Paper I, with the following variants:
* Gaussian variance buffered below by a tiny positive seed;
* Gaussian truncated smoothly (the resulting error joins the
  commutator kernel);
* heat time accumulated at the INPUT vertical coordinate.
  In particular, high vertical derivatives are available in the output
  even if the coefficient earlier in the history varies on a much
  finer scale than the accumulated Gaussian width.

The compact truncation is chosen so that the heat-time derivative still
has an easy representation by two vertical derivatives. The resulting
calculus is in the section "Output differentiation". We also have
the qualitative integral calculus we'll use (differentiating under
the integral) and some quantitative bounds for the heat clock.
-/

open OAI.Analysis.Calculus.RightDerivative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology

namespace VorticityPreparation.VortexLayer.Solver

/-! ## Qualitative calculus for the (regularized) vertical parametrix

A bounded source is fielded through a nonsingular integral kernel, compact in the
source vertical variable on compact sets of the other variables. We allow jumps in
the source time. This section records differentiation under both integrals, including a
one-sided Leibniz rule for the moving upper endpoint.
-/

section Integration
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous in parameters, allowing jumps in the second variable (source time). -/
structure Regular (f : X → ℝ → E) : Prop where
  right (x s) : ContinuousWithinAt (Function.uncurry f) (univ ×ˢ Ici s) (x, s)
  bounded ⦃S⦄ : IsCompact S → ∃ B, ∀ x s, (x, s) ∈ S → ‖f x s‖ ≤ B

namespace Regular

variable {f : X → ℝ → E} {x : X} {a b : ℝ}

theorem comp {p : Y → X} (hf : Regular f) (hp : Continuous p) :
    Regular (fun y => f (p y)) := by
  have h : Continuous (fun z : Y × ℝ => (p z.1, z.2)) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  constructor
  · intro y s
    exact (hf.right (p y) s).comp_of_eq h.continuousWithinAt
      (fun _ hm => ⟨trivial, hm.2⟩) rfl
  · intro S hS
    obtain ⟨B, hB⟩ := hf.bounded (hS.image h)
    exact ⟨B, fun y s hm => hB (p y) s ⟨_, hm, rfl⟩⟩

theorem stronglyMeasurable (hf : Regular f) : StronglyMeasurable (f x) :=
  ContinuousOnR.stronglyMeasurable fun s _ =>
    (hf.right x s).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun _ hm => ⟨trivial, hm.2⟩)

theorem param (hf : Regular f) (s : ℝ) : Continuous fun x => f x s := by
  refine continuous_iff_continuousAt.mpr fun x => (continuousWithinAt_univ _ _).mp ?_
  exact (hf.right x s).comp_of_eq (continuousWithinAt_id.prodMk continuousWithinAt_const)
    (fun _ _ => ⟨trivial, le_refl s⟩) rfl

theorem bound_ae (hf : Regular f) {K : Set X} (hK : IsCompact K) (a b : ℝ) :
    ∃ B, ∀ᵐ s ∂(volume.restrict (Ι a b)), ∀ x ∈ K, ‖f x s‖ ≤ B := by
  obtain ⟨B, hB⟩ := hf.bounded (hK.prod (isCompact_uIcc (a := a) (b := b)))
  exact ⟨B, (ae_restrict_mem measurableSet_uIoc).mono fun _ hs _ hx =>
    hB _ _ ⟨hx, uIoc_subset_uIcc hs⟩⟩

theorem integrable (hf : Regular f) : IntervalIntegrable (f x) volume a b := by
  obtain ⟨B, hB⟩ := hf.bound_ae (isCompact_singleton (x := x)) a b
  apply intervalIntegrable_iff.mpr
  let : IsFiniteMeasure (volume.restrict (Ι a b)) := by unfold uIoc; infer_instance
  exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable B
    (hB.mono fun _ h => h x rfl)

variable [NormedSpace ℝ E]

theorem clm_apply {L : ℝ → E →L[ℝ] E} (hf : Regular f) (hL : Continuous L) :
    Regular (fun x s => L s (f x s)) where
  right x s := (hL.comp continuous_snd).continuousWithinAt.clm_apply (hf.right x s)
  bounded S hS := by
    obtain ⟨B, hB⟩ := hf.bounded hS
    obtain ⟨C, hC⟩ := (hS.image continuous_snd).exists_bound_of_continuousOn hL.continuousOn
    exact ⟨C * B, fun x s hs => (L s).le_of_opNorm_le_of_le (hC s ⟨_, hs, rfl⟩) (hB x s hs)⟩

theorem primitive [WeaklyLocallyCompactSpace X] [FirstCountableTopology X]
    (hf : Regular f) :
    Continuous (fun p : X × ℝ => ∫ s in a..p.2, f p.1 s) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, b⟩
  obtain ⟨l, hl⟩ := exists_lt (min a b)
  obtain ⟨r, hr⟩ := exists_gt (max a b)
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨B, hB⟩ := hf.bound_ae hK l r
  exact intervalIntegral.continuousAt_parametric_primitive_of_dominated (fun _ => B) l r
    (fun _ => hf.stronglyMeasurable.aestronglyMeasurable)
    (eventually_of_mem hx fun y hy => hB.mono fun _ h => h y hy)
    intervalIntegrable_const (.of_forall fun s => (hf.param s).continuousAt)
    ⟨(lt_min_iff.mp hl).1, (max_lt_iff.mp hr).1⟩
    ⟨(lt_min_iff.mp hl).2, (max_lt_iff.mp hr).2⟩ (measure_singleton _)

variable {F F' : ℝ → ℝ → E}

theorem deriv_integral (hF : Regular F) (hF' : Regular F')
    (hd : ∀ t s, HasDerivAt (fun r => F r s) (F' t s) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in a..b, F r s) (∫ s in a..b, F' t s) t := by
  obtain ⟨K, hK, ht⟩ := exists_compact_mem_nhds t
  obtain ⟨B, hB⟩ := hF'.bound_ae hK a b
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le ht
    (.of_forall fun _ => hF.stronglyMeasurable.aestronglyMeasurable)
    hF.integrable hF'.stronglyMeasurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).mp hB)
    intervalIntegrable_const (.of_forall fun s _ r _ => hd r s)).2

variable [CompleteSpace E]

private theorem deriv_short (hF : Regular F) (t : ℝ) :
    HasDerivWithinAt (fun r => ∫ s in t..r, F r s) (F t t) (Ici t) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hF.right t t) ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ),
    self_mem_nhdsWithin] with r hr htr
  rw [intervalIntegral.integral_same, sub_zero, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hF.integrable intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le htr]
  intro s hs
  have hdist : dist (r, s) (t, t) < δ := by
    rw [Prod.dist_eq]
    refine max_lt hr (lt_of_le_of_lt ?_ (Metric.mem_ball.mp hr))
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
    exact (sub_le_sub_right hs.2 t).trans (le_abs_self _)
  rw [← dist_eq_norm_sub]
  exact (@h (r, s) ⟨trivial, hs.1.le⟩ hdist).le

theorem deriv_moving (hF : Regular F) (hF' : Regular F')
    (hd : ∀ t s, HasDerivAt (fun r => F r s) (F' t s) t) (t : ℝ) :
    HasDerivWithinAt (fun r => ∫ s in a..r, F r s)
      (F t t + ∫ s in a..t, F' t s) (Ici t) t := by
  have e (r) : (∫ s in a..r, F r s) =
      (∫ s in t..r, F r s) + ∫ s in a..t, F r s := by
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hF.integrable hF.integrable]
  rw [funext e]
  exact (hF.deriv_short t).add ((hF.deriv_integral hF' hd t).hasDerivWithinAt)

end Regular

/-- Admissible source after extending by clipping time. -/
structure IsSource (f : ℝ → ℝ → E) : Prop where
  spatial (s) : Continuous (f s)
  right (s z) : ContinuousWithinAt (fun r => f r z) (Ici s) s
  bounded : ∃ B, ∀ s z, ‖f s z‖ ≤ B

/-- Continuous kernel, compactly supported in the integration variable
on compact sets of the other parameters. -/
structure CompactKernel (K : X → ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (fun p : (X × ℝ) × ℝ => K p.1.1 p.1.2 p.2)
  support ⦃S⦄ : IsCompact S → ∃ L : Set ℝ, IsCompact L ∧
    ∀ x s, (x, s) ∈ S → ∀ z, z ∉ L → K x s z = 0

namespace CompactKernel

variable {K : X → ℝ → ℝ → ℝ}

theorem comp {p : Y → X} (hK : CompactKernel K) (hp : Continuous p) :
    CompactKernel (fun y => K (p y)) := by
  have h : Continuous (fun z : Y × ℝ => (p z.1, z.2)) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  constructor
  · exact hK.cont.comp ((h.comp continuous_fst).prodMk continuous_snd)
  · intro S hS
    obtain ⟨L, hL, h'⟩ := hK.support (hS.image h)
    exact ⟨L, hL, fun y s hys => h' (p y) s ⟨_, hys, rfl⟩⟩

theorem add {L : X → ℝ → ℝ → ℝ} (hK : CompactKernel K) (hL : CompactKernel L) :
    CompactKernel (fun x s y => K x s y + L x s y) := by
  refine ⟨hK.cont.add hL.cont, fun S hS => ?_⟩
  obtain ⟨A, hA, h⟩ := hK.support hS
  obtain ⟨B, hB, h'⟩ := hL.support hS
  refine ⟨A ∪ B, hA.union hB, fun x s he z hz => ?_⟩
  rw [h x s he z (fun hm => hz (Or.inl hm)), h' x s he z (fun hm => hz (Or.inr hm)), add_zero]

theorem mul {g : X → ℝ → ℝ → ℝ} (hK : CompactKernel K)
    (hg : Continuous (fun p : (X × ℝ) × ℝ => g p.1.1 p.1.2 p.2)) :
    CompactKernel (fun x s y => g x s y * K x s y) := by
  refine ⟨hg.mul hK.cont, fun S hS => ?_⟩
  obtain ⟨L, hL, h⟩ := hK.support hS
  exact ⟨L, hL, fun x s he z hz => mul_eq_zero_of_right _ (h x s he z hz)⟩

variable [NormedSpace ℝ E] {f : ℝ → ℝ → E}

private theorem domination (hK : CompactKernel K) (hf : IsSource f)
    {S : Set (X × ℝ)} (hS : IsCompact S) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ x s, (x, s) ∈ S → ∀ z, ‖K x s z • f s z‖ ≤ g z := by
  obtain ⟨B, hB⟩ := hf.bounded
  obtain ⟨L, hL, hs⟩ := hK.support hS
  obtain ⟨C, hC⟩ := ((hS.prod hL).image hK.cont.norm).bddAbove
  refine ⟨L.indicator (fun _ => C * B),
    (continuousOn_const.integrableOn_compact hL).integrable_indicator hL.measurableSet, ?_⟩
  intro x s hx z
  by_cases hz : z ∈ L
  · rw [indicator_of_mem hz, norm_smul]
    exact mul_le_mul_of_nonneg (hC ⟨((x, s), z), ⟨hx, hz⟩, rfl⟩) (hB s z)
      (norm_nonneg _) ((norm_nonneg _).trans (hB s z))
  · simp [hz, hs x s hx z hz]

theorem integrable (hK : CompactKernel K) (hf : IsSource f) (x : X) (s : ℝ) :
    Integrable (fun z => K x s z • f s z) := by
  obtain ⟨g, hg, h⟩ := hK.domination hf (isCompact_singleton (x := (x, s)))
  have hc : Continuous (K x s) :=
    hK.cont.comp ((continuous_const (y := (x, s))).prodMk continuous_id)
  exact hg.mono' (hc.smul (hf.spatial s)).aestronglyMeasurable (.of_forall (h x s rfl))

theorem regular [FirstCountableTopology X] [WeaklyLocallyCompactSpace X]
    (hK : CompactKernel K) (hf : IsSource f) :
    Regular (fun x s => ∫ z, K x s z • f s z) where
  right x s := by
    obtain ⟨S, hS, hx⟩ := exists_compact_mem_nhds (x, s)
    obtain ⟨g, hg, h⟩ := hK.domination hf hS
    apply continuousWithinAt_of_dominated
      (.of_forall fun _ => (hK.integrable hf _ _).aestronglyMeasurable)
      (eventually_of_mem (mem_nhdsWithin_of_mem_nhds hx) fun _ hm =>
        .of_forall (h _ _ hm)) hg
    refine .of_forall fun z => ?_
    exact (hK.cont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt.smul
      ((hf.right s z).comp_of_eq continuousWithinAt_snd (fun _ hm => hm.2) rfl)
  bounded S hS := by
    obtain ⟨g, hg, h⟩ := hK.domination hf hS
    exact ⟨_, fun x s hx => norm_integral_le_of_norm_le hg (.of_forall (h x s hx))⟩

theorem deriv {P P' : ℝ → ℝ → ℝ → ℝ}
    (hP : CompactKernel P) (hP' : CompactKernel P') (hf : IsSource f) (s : ℝ)
    (hd : ∀ t z, HasDerivAt (fun r => P r s z) (P' t s z) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ z, P r s z • f s z) (∫ z, P' t s z • f s z) t := by
  obtain ⟨S, hS, ht⟩ := exists_compact_mem_nhds t
  obtain ⟨g, hg, h⟩ := hP'.domination hf (hS.prod (isCompact_singleton (x := s)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le ht
    (.of_forall fun r => (hP.integrable hf r s).aestronglyMeasurable)
    (hP.integrable hf t s) ((hP'.integrable hf t s).aestronglyMeasurable)
    (.of_forall fun z r hr => h r s ⟨hr, rfl⟩ z) hg
    (.of_forall fun z r _ => (hd r z).smul_const _)).2

end CompactKernel
end Integration

/-! ## Frozen Gaussian -/

namespace Profile

/-! The truncated Gaussian density and its companion flux. -/

local notation "χ" => Real.smoothTransition

def bell (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 4))
def room (L x : ℝ) := L - x ^ 2 / 4
def core (L x : ℝ) := bell x * χ (room L x)
def tail (L x : ℝ) := bell x * deriv χ (room L x)
def raw (L x : ℝ) := core L x + tail L x

def mass (L : ℝ) := ∫ x, raw L x
/-- The mass-one density. -/
def phi (L x : ℝ) := (mass L)⁻¹ * raw L x
/-- The companion profile: chosen to realize the exact kernel identities. -/
def flux (L x : ℝ) := (mass L)⁻¹ * core L x

variable (L : ℝ)

lemma smooth_bell : ContDiff ℝ ∞ bell := by unfold bell; fun_prop
lemma smooth_room : ContDiff ℝ ∞ (room L) := by unfold room; fun_prop

lemma smooth_core : ContDiff ℝ ∞ (core L) :=
  smooth_bell.mul (Real.smoothTransition.contDiff.comp (smooth_room L))

lemma smooth_tail : ContDiff ℝ ∞ (tail L) :=
  smooth_bell.mul ((contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.comp
    (smooth_room L))

lemma smooth_raw : ContDiff ℝ ∞ (raw L) := (smooth_core L).add (smooth_tail L)
lemma smooth_phi : ContDiff ℝ ∞ (phi L) := contDiff_const.mul (smooth_raw L)
lemma smooth_flux : ContDiff ℝ ∞ (flux L) := contDiff_const.mul (smooth_core L)

lemma flux_deriv (x : ℝ) : deriv (flux L) x = -(x / 2) * phi L x := by
  have hquad : HasDerivAt (fun x => x ^ 2 / 4) (x / 2) x :=
    (((hasDerivAt_id' x).pow 2).div_const 4).congr_deriv (by ring)
  have hr : HasDerivAt (room L) (-(x / 2)) x := hquad.const_sub L
  have hb : HasDerivAt bell (bell x * (-(x / 2))) x := hquad.neg.exp
  have hc := ((contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).1
    (room L x)).hasDerivAt
  refine (((hb.mul (hc.comp x hr)).const_mul (mass L)⁻¹).deriv).trans ?_
  simp only [phi, raw, core, tail, Function.comp_apply]
  ring

lemma flux_second (x : ℝ) :
    iteratedDeriv 2 (flux L) x = -(phi L x + x * deriv (phi L) x) / 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (flux_deriv L)]
  have hd := ((smooth_phi L).differentiable (by decide) x).hasDerivAt
  refine (((hasDerivAt_id' x).div_const 2).neg.mul hd).deriv.trans ?_
  simp only [Pi.neg_apply]
  ring

lemma tail_nonneg (x : ℝ) : 0 ≤ tail L x :=
  mul_nonneg (Real.exp_pos _).le Real.smoothTransition.monotone.deriv_nonneg

lemma raw_nonneg (x : ℝ) : 0 ≤ raw L x :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)) (tail_nonneg L x)

lemma phi_nonneg (x : ℝ) : 0 ≤ phi L x :=
  mul_nonneg (inv_nonneg.mpr (integral_nonneg (raw_nonneg L))) (raw_nonneg L x)

variable {L} (hL : 2 ≤ L)
include hL

private lemma outside {x : ℝ} (hx : 2 * L < |x|) :
    raw L x = 0 ∧ core L x = 0 := by
  have hr : room L x < 0 := by
    have : (2 * L) ^ 2 < x ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (by linarith : 0 < 2 * L)])
    unfold room
    nlinarith
  have he : χ =ᶠ[𝓝 (room L x)] fun _ => 0 :=
    (gt_mem_nhds hr).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
  simp [raw, core, tail, he.self_of_nhds, he.deriv_eq]

omit hL in
private lemma vanishes (f : ℝ → ℝ) (h : ∀ x, 2 * L < |x| → f x = 0)
    (j : ℕ) {x : ℝ} (hx : 2 * L < |x|) : iteratedDeriv j f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hx)).mono h
  rw [he.iteratedDeriv_eq]
  simp

lemma phi_vanish (j : ℕ) {x : ℝ} (hx : 2 * L < |x|) :
    iteratedDeriv j (phi L) x = 0 :=
  vanishes _ (fun _ h => mul_eq_zero_of_right _ (outside hL h).1) j hx

lemma flux_vanish (j : ℕ) {x : ℝ} (hx : 2 * L < |x|) :
    iteratedDeriv j (flux L) x = 0 :=
  vanishes _ (fun _ h => mul_eq_zero_of_right _ (outside hL h).2) j hx

lemma integrable_raw : Integrable (raw L) :=
  (smooth_raw L).continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_Icc (a := -(2 * L)) (b := 2 * L))
      (fun _ hx => abs_le.mp (le_of_not_gt fun h => hx (outside hL h).1)))

lemma one_le_mass : 1 ≤ mass L := calc
  (1 : ℝ) = ∫ _x in Icc (-1 : ℝ) 1, (1 / 2 : ℝ) := by norm_num
  _ ≤ ∫ x in Icc (-1 : ℝ) 1, raw L x := by
    refine setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
      (integrable_raw hL).integrableOn measurableSet_Icc fun x hx => ?_
    have hx2 : x ^ 2 ≤ 1 := by simpa using sq_le_sq' hx.1 hx.2
    refine le_add_of_le_of_nonneg ?_ (tail_nonneg L x)
    rw [core, Real.smoothTransition.one_of_one_le (by unfold room; linarith), mul_one]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  _ ≤ mass L :=
    setIntegral_le_integral (integrable_raw hL) (.of_forall (raw_nonneg L))

lemma integral_phi : (∫ x, phi L x) = 1 := by
  unfold phi
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (zero_lt_one.trans_le (one_le_mass hL)).ne'

end Profile

namespace Problem

variable {Q : ℕ} {vis : Bool} (p : Problem Q vis)

/-- The seed width bottlenecks the maximal regularity bound
through its logarithm. -/
def seed := Real.exp (-4 * p.w.cap)

lemma seed_pos : 0 < p.seed := Real.exp_pos _

/-- A strictly positive function, affine on and to the right of zero. For
smoothness arguments we extend the heat kernel even to reversed times. -/
def rectify (x : ℝ) :=
  p.seed ^ 2 + x * Real.smoothTransition (2 + (4 * x) / (p.seed ^ 2))

def diffusion (t y : ℝ) := p.a t y * p.d t ^ 2

/-- Accumulated diffusion at a fixed input point. -/
def history (t s y : ℝ) := ∫ r in s..t, p.diffusion r y

/-- Gaussian width: the heat clock, including a tiny seed, to power 1/2. -/
def width (t s y : ℝ) := √(p.rectify (p.history t s y))

/-- The coefficient of width-squared growth, in units of d². -/
def rate (t s y : ℝ) := deriv p.rectify (p.history t s y) * p.a t y

lemma rectify_smooth : ContDiff ℝ ∞ p.rectify := by unfold rectify; fun_prop

lemma rectify_pos (x : ℝ) : 0 < p.rectify x := by
  have he := pow_pos p.seed_pos 2
  unfold rectify
  rcases le_or_gt (2 + (4 * x) / (p.seed ^ 2)) 0 with hx | hx
  · rwa [Real.smoothTransition.zero_of_nonpos hx, mul_zero, add_zero]
  rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ he] at hx
  generalize 2 + 4 * x / p.seed ^ 2 = z
  nlinarith [Real.smoothTransition.nonneg z, Real.smoothTransition.le_one z]

lemma width_pos (t s y : ℝ) : 0 < p.width t s y :=
  Real.sqrt_pos.2 (p.rectify_pos _)

lemma rectify_eq {x : ℝ} (hx : 0 ≤ x) : p.rectify =ᶠ[𝓝 x] fun u => p.seed ^ 2 + u := by
  have hc : Continuous (fun x => 2 + (4 * x) / (p.seed ^ 2)) := by fun_prop
  have hx' : 1 < 2 + (4 * x) / (p.seed ^ 2) :=
    lt_add_of_lt_of_nonneg (by norm_num) (by positivity)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx')] with u hu
  rw [rectify, Real.smoothTransition.one_of_one_le hu.le, mul_one]

lemma width_same (t y : ℝ) : p.width t t y = p.seed := by
  rw [width, history, intervalIntegral.integral_same,
    (p.rectify_eq le_rfl).self_of_nhds]
  simp [Real.sqrt_sq p.seed_pos.le]

namespace Good
variable {p} (h : p.Good)
include h

lemma K_pos : 0 < p.K := zero_lt_two.trans_le h.two_K

lemma d_pos (t : ℝ) : 0 < p.d t := (Real.exp_pos _).trans_le (h.d_range t).1

lemma a_range (t y : ℝ) : p.a t y ∈ Icc 0 p.K := by
  cases vis with
  | false => rw [h.zero rfl t]; exact ⟨le_rfl, h.K_pos.le⟩
  | true => exact Icc_subset_Icc_left (inv_pos.mpr h.K_pos).le (h.elliptic rfl t y)

lemma diffusion_nonneg (t y : ℝ) : 0 ≤ p.diffusion t y :=
  mul_nonneg (h.a_range t y).1 (sq_nonneg _)

lemma history_nonneg {t s : ℝ} (hst : s ≤ t) (y) : 0 ≤ p.history t s y :=
  intervalIntegral.integral_nonneg hst fun _ _ => h.diffusion_nonneg _ _

lemma width_eq {t s : ℝ} (hst : s ≤ t) (y) :
    p.width t s y = √(p.seed ^ 2 + p.history t s y) :=
  congrArg Real.sqrt (p.rectify_eq (h.history_nonneg hst y)).self_of_nhds

lemma rate_eq {t s : ℝ} (hst : s ≤ t) (y) :
    p.rate t s y = p.a t y := by
  rw [rate, (p.rectify_eq (h.history_nonneg hst y)).deriv_eq]
  simp

lemma a_cont : Continuous (Function.uncurry p.a) :=
  continuousOn_univ.mp h.a_smooth.continuousOn

lemma a_contDiff (t : ℝ) : ContDiff ℝ ∞ (p.a t) :=
  contDiff_iff_contDiffAt.mpr fun _ => h.a_smooth.smooth trivial

lemma diffusion_cont : Continuous (Function.uncurry p.diffusion) :=
  h.a_cont.mul ((h.d_cont.comp continuous_fst).pow 2)

lemma diffusion_param (y : ℝ) : Continuous (fun r => p.diffusion r y) :=
  h.diffusion_cont.comp₂ continuous_id continuous_const

section
variable {X : Type*} [TopologicalSpace X] {t s y : X → ℝ}

lemma history_cont (ht : Continuous t) (hs : Continuous s) (hy : Continuous y) :
    Continuous (fun x => p.history (t x) (s x) (y x)) := by
  have hc := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) (f := fun y r => p.diffusion r y)
    (h.diffusion_cont.comp continuous_swap)
  refine ((hc.comp₂ hy ht).sub (hc.comp₂ hy hs)).congr fun x => ?_
  have hi := (h.diffusion_param (y x)).intervalIntegrable (μ := volume)
  exact intervalIntegral.integral_interval_sub_left (hi ..) (hi ..)

lemma width_cont (ht : Continuous t) (hs : Continuous s) (hy : Continuous y) :
    Continuous (fun x => p.width (t x) (s x) (y x)) :=
  (p.rectify_smooth.continuous.comp (h.history_cont ht hs hy)).sqrt

lemma rate_cont (ht : Continuous t) (hs : Continuous s) (hy : Continuous y) :
    Continuous (fun x => p.rate (t x) (s x) (y x)) :=
  ((contDiff_infty_iff_deriv.mp p.rectify_smooth).2.continuous.comp
    (h.history_cont ht hs hy)).mul (h.a_cont.comp₂ ht hy)
end

lemma width_deriv (t s y : ℝ) :
    HasDerivAt (fun r => p.width r s y)
      (p.rate t s y * p.d t ^ 2 / (2 * p.width t s y)) t := by
  have hc := h.diffusion_param y
  have hj : HasDerivAt (fun r => p.history r s y) (p.diffusion t y) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [rate, mul_assoc]
  exact (((p.rectify_smooth.differentiable (by decide) _).hasDerivAt).comp t hj).sqrt
    (p.rectify_pos _).ne'

lemma width_bounded {S : Set (ℝ × ℝ)} (hc : IsCompact S) :
    ∃ B, ∀ t s, (t, s) ∈ S → ∀ y, p.width t s y ≤ B := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    ((continuous_fst.sub continuous_snd).continuousOn)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(p.K * C)) (b := p.K * C))
    |>.exists_bound_of_continuousOn (p.rectify_smooth.continuous.sqrt.continuousOn)
  refine ⟨B, fun t s hs y => (le_abs_self _).trans (hB (p.history t s y) (abs_le.mp ?_))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC (t, s) hs) h.K_pos.le)
  refine intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => p.diffusion r y) fun r _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (h.diffusion_nonneg r y)]
  exact (mul_le_of_le_one_right (h.a_range r y).1
    (pow_le_one₀ (h.d_pos r).le (h.d_range r).2)).trans (h.a_range r y).2

end Good

/-- The two output parameters are time and vertical coordinate; likewise at input. -/
abbrev Kernel := (ℝ × ℝ) → ℝ → ℝ → ℝ

open Profile

def atom (f : ℝ → ℝ) (j : ℕ) : Kernel := fun x s y =>
  let σ := p.width x.1 s y
  σ⁻¹ * (p.d x.1 / σ) ^ j * iteratedDeriv j f ((x.2 - y) / σ)

/-- Frozen heat kernel, with any number of scaled vertical derivatives. -/
def kernel := p.atom (phi p.K)

/-- Commutator kernel (includes Gaussian truncation errors), also with an order
shift on both profiles. The case j=2 enters the parametrix. -/
def comm (j : ℕ) : Kernel := fun x s y =>
  p.rate x.1 s y * p.atom (flux p.K) j x s y - p.a x.1 x.2 * p.kernel j x s y

namespace Good

variable {p} (h : p.Good) {f : ℝ → ℝ} (j : ℕ)
include h

lemma kernel_vanish {t z s y : ℝ} (hx : 2 * p.K * p.width t s y < |z - y|) :
    p.kernel j (t, z) s y = 0 ∧ p.comm j (t, z) s y = 0 := by
  have hx' : 2 * p.K < |(z - y) / p.width t s y| := by
    rwa [abs_div, abs_of_pos (p.width_pos ..), lt_div_iff₀ (p.width_pos ..)]
  simp [kernel, comm, atom, phi_vanish h.two_K j hx', flux_vanish h.two_K j hx']

private lemma compact_of_vanish (K : Kernel)
    (hc : Continuous (fun x : ((ℝ × ℝ) × ℝ) × ℝ => K x.1.1 x.1.2 x.2))
    (hv : ∀ t z s y, 2 * p.K * p.width t s y < |z - y| → K (t, z) s y = 0) :
    CompactKernel K := by
  refine ⟨hc, fun S hS => ?_⟩
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (continuous_fst.snd.continuousOn)
  obtain ⟨B, hB⟩ := h.width_bounded (hS.image (continuous_fst.fst.prodMk continuous_snd))
  refine ⟨_, isCompact_Icc (a := -(C + 2 * p.K * B)) (b := C + 2 * p.K * B), ?_⟩
  rintro ⟨t, z⟩ s hm y hy
  refine hv t z s y (lt_of_not_ge fun hl => hy ?_)
  apply abs_le.mp
  rw [show y = z - (z - y) by abel]
  exact (abs_sub _ _).trans (add_le_add (hC _ hm)
    (hl.trans (mul_le_mul_of_nonneg_left (hB t s ⟨_, hm, rfl⟩ y)
      (mul_nonneg zero_le_two h.K_pos.le))))

private lemma atom_cont (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x : ((ℝ × ℝ) × ℝ) × ℝ => p.atom f j x.1.1 x.1.2 x.2) := by
  have ht : Continuous (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x.1.1.1) := by fun_prop
  have hw := h.width_cont ht continuous_fst.snd continuous_snd
  have hj := (hf.differentiable_iteratedDeriv j
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))).continuous
  refine ((hw.inv₀ (fun _ => (p.width_pos ..).ne')).mul
    (((h.d_cont.comp ht).div hw (fun _ => (p.width_pos ..).ne')).pow j)).mul ?_
  exact hj.comp ((continuous_fst.fst.snd.sub continuous_snd).div hw
    (fun _ => (p.width_pos ..).ne'))

lemma kernel_compact : CompactKernel (p.kernel j) :=
  h.compact_of_vanish _ (h.atom_cont j (smooth_phi _)) (fun _ _ _ _ hx => (h.kernel_vanish j hx).1)

lemma comm_compact : CompactKernel (p.comm j) := by
  refine h.compact_of_vanish _ ?_ (fun _ _ _ _ hx => (h.kernel_vanish j hx).2)
  exact ((h.rate_cont continuous_fst.fst.fst continuous_fst.snd continuous_snd).mul
    (h.atom_cont j (smooth_flux _))).sub
    ((h.a_cont.comp continuous_fst.fst).mul (h.kernel_compact j).cont)

/-! ### Output differentiation -/

lemma atom_deriv (hf : ContDiff ℝ ∞ f) (t z s y : ℝ) :
    HasDerivAt (fun z => p.atom f j (t, z) s y)
      ((p.d t)⁻¹ * p.atom f (j + 1) (t, z) s y) z := by
  have hf' := hf.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
  have hz := ((hasDerivAt_id' z).sub_const y).div_const (p.width t s y)
  simp only [atom]
  refine (((hf' _).hasDerivAt.comp z hz).const_mul _).congr_deriv ?_
  rw [iteratedDeriv_succ, pow_succ, eq_inv_mul_iff_mul_eq₀ (h.d_pos t).ne']
  ring

lemma kernel_deriv (t z s y : ℝ) :
    HasDerivAt (fun z => p.kernel j (t, z) s y)
      ((p.d t)⁻¹ * p.kernel (j + 1) (t, z) s y) z :=
  h.atom_deriv j (smooth_phi _) t z s y

lemma comm_deriv (t z s y : ℝ) :
    HasDerivAt (fun z => p.comm j (t, z) s y)
      ((p.d t)⁻¹ * p.comm (j + 1) (t, z) s y + (-deriv (p.a t) z) * p.kernel j (t, z) s y) z := by
  have ha := ((h.a_contDiff t).differentiable (by decide) z).hasDerivAt
  simp only [comm]
  refine (((h.atom_deriv j (smooth_flux _) t z s y).const_mul _).sub
    (ha.mul (h.kernel_deriv j t z s y))).congr_deriv ?_
  ring

/-- Time derivative is diffusion plus a commutator. First do the cancellation
to get a single profile on the RHS (`flux`, the truncated Gaussian).
Its second derivative encodes the scaling derivative of `phi`. -/
lemma kernel_time (t z s y : ℝ) :
    HasDerivAt (fun t => p.kernel 0 (t, z) s y)
      (p.a t z * p.kernel 2 (t, z) s y + p.comm 2 (t, z) s y) t := by
  simp only [comm, add_sub_cancel, kernel, atom, iteratedDeriv_zero, pow_zero, mul_one]
  have hw := p.width_pos t s y
  have hd := h.width_deriv t s y
  have hf := (smooth_phi p.K).differentiable (by decide)
  refine ((hd.inv hw.ne').mul
    ((hf _).hasDerivAt.comp t ((hasDerivAt_const t (z - y)).div hd hw.ne'))).congr_deriv ?_
  rw [flux_second]
  simp only [Function.comp_apply, Pi.inv_apply, Pi.div_apply]
  field_simp
  ring

end Good

/-- Initial-time mollifier. -/
def spot (x : ℝ) := p.seed⁻¹ * phi p.K (x / p.seed)

lemma spot_nonneg (x : ℝ) : 0 ≤ p.spot x :=
  mul_nonneg (inv_pos.mpr p.seed_pos).le (phi_nonneg ..)

lemma kernel_same (t z y : ℝ) : p.kernel 0 (t, z) t y = p.spot (z - y) := by
  simp [kernel, spot, atom, width_same]

namespace Good

variable {p} (h : p.Good)
include h

lemma integral_spot : (∫ x, p.spot x) = 1 := by
  unfold spot
  rw [integral_const_mul, Measure.integral_comp_div, integral_phi h.two_K,
    smul_eq_mul, mul_one, abs_of_pos p.seed_pos, inv_mul_cancel₀ p.seed_pos.ne']

lemma integrable_spot : Integrable p.spot := by
  by_contra h'
  have := h.integral_spot
  rw [integral_undef h'] at this
  exact zero_ne_one this

lemma spot_vanish {x : ℝ} (hx : 2 * p.K * p.seed < |x|) : p.spot x = 0 := by
  have hz : 2 * p.K < |x / p.seed| := by
    rwa [abs_div, abs_of_pos p.seed_pos, lt_div_iff₀ p.seed_pos]
  have he := phi_vanish h.two_K 0 hz
  rw [iteratedDeriv_zero] at he
  rw [spot, he, mul_zero]

lemma comm_euler (hv : vis = false) (j : ℕ) (t z s y : ℝ) : p.comm j (t, z) s y = 0 := by
  simp [comm, rate, h.zero hv]

end Good

/-! ## The accumulated vertical heat clock

Three comparisons for widths:

1. uniform in vertical point, up to ellipticity losses;
2. at most the largest diffusion length during this history, up to
   time-span and ellipticity losses;
3. if viscous, at least `√(t-s) * d t` up to local-scale and ellipticity
   losses, by the last part of the history.

-/

namespace Good
variable {p} {s t : ℝ} (h : p.Good)
include h

lemma width_sq (hst : s ≤ t) (y) :
    p.width t s y ^ 2 = p.seed ^ 2 + p.history t s y := by
  rw [h.width_eq hst, Real.sq_sqrt (add_nonneg (sq_nonneg _) (h.history_nonneg hst y))]

lemma seed_le_width (hst : s ≤ t) (y) : p.seed ≤ p.width t s y := by
  apply le_of_sq_le_sq _ (p.width_pos ..).le
  rw [h.width_sq hst]
  exact le_add_of_nonneg_right (h.history_nonneg hst y)

lemma width_compare (hst : s ≤ t) (y z) :
    p.width t s y ≤ p.K * p.width t s z := by
  apply le_of_sq_le_sq _ (mul_nonneg h.K_pos.le (p.width_pos ..).le)
  rw [mul_pow, h.width_sq hst, h.width_sq hst, mul_add]
  have hK := one_le_pow₀ (one_le_two.trans h.two_K) (n := 2)
  apply add_le_add (le_mul_of_one_le_left (sq_nonneg _) hK)
  rw [history, history, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hst ((h.diffusion_param y).intervalIntegrable ..)
    ((continuous_const.mul (h.diffusion_param z)).intervalIntegrable ..)
  intro r _
  simp only [Pi.mul_apply, diffusion, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  cases vis with
  | false => simp [h.zero rfl]
  | true => pay [(h.elliptic rfl r y).2, (h.elliptic rfl r z).1, h.K_pos]

lemma seed_small (t) : p.seed ≤ p.d t :=
  (Real.exp_le_exp.mpr (by linarith [p.w.cap_nonneg])).trans (h.d_range t).1

lemma width_upper (hst : s ≤ t) (hK : t - s ≤ p.K) :
    ∃ r ∈ Icc s t, ∀ y, p.width t s y ≤ p.K ^ 2 * p.d r := by
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    h.d_cont.continuousOn
  refine ⟨r, hr, fun y => ?_⟩
  have hb : p.history t s y ≤ ∫ _ in s..t, p.K * p.d r ^ 2 := by
    apply intervalIntegral.integral_mono_on hst ((h.diffusion_param y).intervalIntegrable ..)
      intervalIntegrable_const
    intro j hj
    exact mul_le_mul (h.a_range j y).2
      (pow_le_pow_left₀ (h.d_pos j).le (hm hj) _) (sq_nonneg _) h.K_pos.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (h.d_pos r).le)
  rw [h.width_sq hst]
  pay [h.two_K, h.seed_small r, p.seed_pos, hK, hb]

lemma width_lower (hv : vis = true) (hst : s ≤ t) (hK : t - s ≤ p.K) (y) :
    (t - s) * p.d t ^ 2 ≤ p.K ^ 5 * p.width t s y ^ 2 := by
  let δ := (t - s) / p.K ^ 2
  have hδ : δ ∈ Icc 0 (t - s) :=
    ⟨div_nonneg (sub_nonneg.mpr hst) (sq_nonneg _),
      div_le_self (sub_nonneg.mpr hst) (one_le_pow₀ (one_le_two.trans h.two_K))⟩
  have hm : t - δ ≤ t := sub_le_self _ hδ.1
  have hδK : δ ≤ p.K⁻¹ := by unfold δ; pay [hK, h.K_pos]
  have hi := (h.diffusion_param y).intervalIntegrable (μ := volume)
  have hb : (∫ _ in t - δ..t, p.d t ^ 2 / p.K ^ 3) ≤ p.history t s y := calc
    _ ≤ p.history t (t - δ) y := by
      refine intervalIntegral.integral_mono_on hm intervalIntegrable_const (hi ..) ?_
      rintro r ⟨h₁, h₂⟩
      have hd := h.d_local t r (abs_le.mpr (by constructor <;> linarith))
      rw [diffusion]
      pay [h.K_pos, h.d_pos t, hd, (h.elliptic hv r y).1]
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith [hδ.2]) hm le_rfl
      (.of_forall (fun _ => h.diffusion_nonneg _ _)) (hi ..)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hb
  unfold δ at hb
  rw [h.width_sq hst]
  pay [hb, h.K_pos, sub_nonneg.mpr hst, h.d_pos t, p.seed_pos]

end Good

end Problem
end VorticityPreparation.VortexLayer.Solver

end

end OAI.MathematicalPhysics.NavierStokes
