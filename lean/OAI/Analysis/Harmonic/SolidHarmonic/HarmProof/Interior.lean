module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.MaximumPrinciple.Scalar
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Interior estimates

Applying the cut Newtonian potential to the Laplacian gives interior
smoothness and the first derivative bound. Iteration on shrinking
balls gives analytic estimates for harmonic functions. Also get a weak
harmonicity criterion using the same smooth-kernel reproduction.
Also: Liouville, maximum principle, harmonic and potential calculus
(including local Poincaré for potential velocities).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.MaximumPrinciple OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

open Filter Metric Set
open scoped Topology ContDiff

namespace SolidHarmonic.HarmProof

open scoped FastNormed FastVector

/-! ## Newton representation and interior bounds -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : R3 → E} {x : R3} {r A : ℝ}

omit [CompleteSpace E] in
theorem cut_smooth {k : ℕ∞} (b : ContDiffBump x)
    (hf : ∀ z ∈ tsupport b, ContDiffAt ℝ k f z) :
    ContDiff ℝ k (fun z => b z • f z) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ tsupport b
  · exact b.contDiff.contDiffAt.smul (hf z hz)
  refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
  simp [hw]

variable [KernelTheory]

section Weak

open _root_.MeasureTheory

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
variable {ι : Type*} (L : ι → E →L[ℝ] D)
  (sep : ∀ {a b}, (∀ i, L i a = L i b) → a = b)
include sep

/-- Weak hypothesis suffices to get the reproduction formula:
apply Newton in each projection. -/
theorem representation (hr : 0 < r) (hc : ContinuousOn f (ball x r))
    (hf : ∀ i, IsHarmonicOn (L i ∘ f) (ball x r)) :
    ∃ g, Continuous g ∧ EqOn g f (closedBall x (3 * r / 8)) ∧
      f =ᶠ[𝓝 x] newtonErrorOp r g := by
  let b : ContDiffBump x := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  let g y := b y • f y
  have sub : tsupport b ⊆ ball x r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [b]; linarith)
  have he : EqOn g f (ball x (r / 2)) :=
    fun y hy => by simp [g, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hg : Continuous g := contDiff_zero.mp (cut_smooth b (fun _ hz =>
    (contDiffOn_zero.mpr hc).contDiffAt (isOpen_ball.mem_nhds (sub hz))))
  refine ⟨g, hg, he.mono (closedBall_subset_ball (by linarith)), ?_⟩
  filter_upwards [ball_mem_nhds x (by positivity : 0 < r / 8)] with y hy
  refine sep fun i => ?_
  let F := L i ∘ g
  have hF : ContDiff ℝ 2 F := by
    rw [show F = fun z => b z • (L i ∘ f) z by ext; simp [F, g]]
    exact cut_smooth b (fun z hz => (hf i z (sub hz)).cd2)
  have he' : EqOn F (L i ∘ f) (ball x (r / 2)) :=
    fun _ hz => congrArg (L i) (he hz)
  have hz : newtonianPotential r (coordLaplacian F) y = 0 := by
    apply newtonianPotential_vanish hr
    intro z hz
    have hz' := closedBall_subset_ball' (y := x) (ε₂ := r / 2)
      (by rw [mem_ball] at hy; linarith) hz
    rw [eventuallyEq_coordLaplacian_eq (he'.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz'))]
    exact (hf i z (ball_subset_ball (by linarith) hz')).coordLaplacian_zero
  rw [newtonianPotential_coordLaplacian hF (.inl hr), Pi.add_apply, Pi.neg_apply,
    he' (ball_subset_ball (by linarith) hy)] at hz
  refine (neg_add_eq_zero.mp hz).trans ?_
  rw [newtonErrorOp, newtonErrorOp, ← ContinuousLinearMap.integral_comp_comm]
  · simp [F]
  · have hg' : HasCompactSupport g := b.hasCompactSupport.smul_right
    have hc : Continuous (newtonError r) := continuous_iff_continuousAt.mpr
      fun _ => (newtonEst.newtonError hr 0 _ trivial).smooth.continuousAt
    exact ((hc.comp (continuous_const.sub continuous_id)).smul hg)
      |>.integrable_of_hasCompactSupport hg'.smul_left

theorem smooth_weak (hr : 0 < r) (hc : ContinuousOn f (ball x r))
    (hf : ∀ i, IsHarmonicOn (L i ∘ f) (ball x r)) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨g, hg, _, he⟩ := representation L sep hr hc hf
  exact (smooth_newtonErrorOp hg r).contDiffAt.congr_of_eventuallyEq he

/-- Weak harmonicity criterion via a separating family. -/
public theorem harmonic_of_weak {U} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hf : ∀ i, IsHarmonicOn (L i ∘ f) U) : IsHarmonicOn f U := by
  have h x (hx : x ∈ U) : ContDiffAt ℝ 2 f x := by
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hU x hx
    exact (smooth_weak L sep hr (hc.mono sub) (fun i _ hz => hf i _ (sub hz))).of_le
      (by decide)
  intro x hx
  refine ⟨h x hx, ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  refine sep (fun i => ?_)
  rw [map_zero, ← coordLaplacian_clm _ (h y hy)]
  exact (hf i y hy).coordLaplacian_zero

end Weak

omit [CompleteSpace E] [KernelTheory] in
theorem continuous (hf : IsHarmonicOn f (ball x r)) : ContinuousOn f (ball x r) :=
  fun y hy => (hf y hy).cd2.continuousAt.continuousWithinAt

theorem smoothAt (hf : IsHarmonicAt f x) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hf.eventually
  exact smooth_weak (fun _ : Unit => ContinuousLinearMap.id ℝ E) (fun h => h ())
    hr (continuous (fun _ hy => h hy)) (fun _ _ hy => h hy)

theorem fderivHarm (hf : IsHarmonicAt f x) : IsHarmonicAt (fderiv ℝ f) x := by
  have hc (y) (h : IsHarmonicAt f y) : ContDiffAt ℝ 2 (fderiv ℝ f) y :=
    (smoothAt h).fderiv_right (by decide)
  refine ⟨hc x hf, ?_⟩
  filter_upwards [hf.eventually] with y h
  have hi (i : Fin 3) : coordLaplacian (fderiv ℝ f) y (unitVec i) = 0 := by
    change ContinuousLinearMap.apply ℝ E (unitVec i) (coordLaplacian (fderiv ℝ f) y) = _
    rw [← coordLaplacian_clm _ (hc y h)]
    change coordLaplacian (partialDeriv i f) y = _
    have hl : coordLaplacian f =ᶠ[𝓝 y] 0 := h.coordLaplacian_eq
    rw [← partialDeriv_coordLaplacian i
      ((smoothAt h).of_le (by decide)), partialDeriv_eq_of_eventuallyEq hl i]
    simp
  apply ContinuousLinearMap.ext
  intro v
  rw [← sum_unitVec v]
  simp [hi]

theorem first_deriv (hr : 0 < r) (hf : IsHarmonicOn f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    ‖fderiv ℝ f x‖ ≤ A * (newtonC ^ 2 / r) := by
  obtain ⟨F, hF, he, he'⟩ := representation (fun _ : Unit => ContinuousLinearMap.id ℝ E)
    (fun h => h ()) hr (continuous hf) (fun _ => hf)
  have hb' : ∀ y ∈ closedBall x (3 * r / 8), ‖F y‖ ≤ A := by
    intro y hy
    rw [he hy]
    exact hb y (closedBall_subset_ball (by linarith) hy)
  apply (((newtonErrorOp_jetNorm hF hr x 1 hb').congr he').fderiv_le
    (div_pos hr newtonC_pos) le_rfl).trans_eq
  rw [div_div_eq_mul_div]
  ring

-- Iterate, losing radius `s` each time; optimizing `s ≍ r / k` gives analytic bounds.
theorem iterated_deriv (k : ℕ) {s : ℝ} (hs : 0 < s) (hr : (k : ℝ) * s < r)
    (hf : IsHarmonicOn f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ A * (newtonC ^ 2 / s) ^ k := by
  induction k generalizing E r A with
  | zero =>
    have hx : x ∈ ball x r := mem_ball_self (by simpa using hr)
    simpa using hb x hx
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv, pow_succ', ← mul_assoc]
    rw [Nat.cast_succ, add_mul, one_mul, ← lt_sub_iff_add_lt] at hr
    apply ih hr
    · exact fun y hy => fderivHarm (hf y (ball_subset_ball (sub_le_self _ hs.le) hy))
    · intro y hy
      have hsub : ball y s ⊆ ball x r := by
        rw [mem_ball] at hy
        exact ball_subset_ball' (by linarith)
      exact first_deriv hs (fun z hz => hf z (hsub hz)) (fun z hz => hb z (hsub hz))

theorem factorial_estimate (hr : 0 < r)
    (hf : IsHarmonicOn f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      A * (2 * newtonC ^ 2 * Real.exp 1 / r) ^ k * k.factorial := by
  have hAx := hb x (mem_ball_self hr)
  have hA := (norm_nonneg _).trans hAx
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using hAx
  have hk' : 0 < (k : ℝ) := by positivity
  have hs : (k : ℝ) * (r / 2 / k) < r := by rw [mul_div_cancel₀ _ hk'.ne']; linarith
  apply (iterated_deriv k (by positivity) hs hf hb).trans
  let c := 2 * newtonC ^ 2 / r
  rw [show newtonC ^ 2 / (r / 2 / k) = c * k by dsimp [c]; field_simp,
    show 2 * newtonC ^ 2 * Real.exp 1 / r = c * Real.exp 1 by dsimp [c]; ring,
    mul_pow, mul_pow, mul_assoc, mul_assoc]
  have hc : 0 ≤ c := by unfold c; positivity
  gcongr
  rw [← Real.exp_nat_mul, mul_one]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ hk'.le k)

public theorem interiorEstimate : HarmInterior := by
  refine ⟨?_⟩
  apply Classical.epsilon_spec
  have hC := newtonKernel_bound.one_le
  let B := 2 * newtonC ^ 2 * Real.exp 1
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC))
      (Real.one_le_exp (by norm_num))
  refine ⟨2 * B, by linarith, ?_⟩
  intro E _ _ _ f p r A hr hf hb k
  have hs := smoothAt (hf p (mem_ball_self hr))
  apply jetAt_of_growth (B := B / r) (hs.of_le (WithTop.coe_le_coe.mpr le_top))
    le_rfl (by positivity) (by positivity)
  · exact le_of_eq (by field_simp)
  · intro i _
    rw [Real.rpow_one]
    exact factorial_estimate hr hf hb i

/-! ## Liouville and maximum principle -/

omit [KernelTheory] in
/-- Maximum principle; it is enough to test the boundary condition
at possible maximizers after quadratic perturbation. -/
public theorem maximum_with {s : Set R3} {f : R3 → ℝ} {A : ℝ}
    (hs : IsCompact s) (hc : ContinuousOn f s) (hf : IsHarmonicOn f (interior s))
    (hb : ∀ y ∈ frontier s, ∀ δ : ℝ, 0 < δ →
      IsMaxOn (fun z => f z + δ * ‖z‖ ^ 2) s y → f y ≤ A)
    (x) (hx : x ∈ s) : f x ≤ A := by
  obtain ⟨z, _, hz⟩ := hs.exists_isMaxOn ⟨x, hx⟩
    (continuous_norm.pow 2).continuousOn
  have ht : Tendsto (fun δ => A + δ * ‖z‖ ^ 2) (𝓝[>] 0) (𝓝 A) := by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := A)).add (h.mul_const (‖z‖ ^ 2))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have hcont : ContinuousOn (fun y => f y + δ * ‖y‖ ^ 2) s :=
    hc.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨y, hy, hm⟩ := hs.exists_isMaxOn ⟨x, hx⟩ hcont
  have hyb : y ∈ frontier s := by
    refine ⟨subset_closure hy, fun hi => ?_⟩
    have h := coordLaplacian_nonpos_quad (hf y hi).cd2
      (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
    rw [(hf y hi).coordLaplacian_zero, zero_add] at h
    exact h.not_gt (by positivity)
  calc
    _ ≤ f x + δ * ‖x‖ ^ 2 := le_add_of_nonneg_right (by positivity)
    _ ≤ f y + δ * ‖y‖ ^ 2 := hm hx
    _ ≤ _ := add_le_add (hb y hyb δ hδ hm) (mul_le_mul_of_nonneg_left (hz hy) hδ.le)

public theorem principles : IsHarmonicOn.Principles where
  liouville {E _ _ _ f} hf {A} hb := by
    apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (hf x trivial).cd2.differentiableAt
      (by decide))
    intro x
    rw [← norm_le_zero_iff]
    have ht : Tendsto (fun r => A * newtonC ^ 2 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [mul_div_assoc]
    exact first_deriv hr (fun y _ => hf y trivial) (fun y _ => hb y)
  maximum hf hs hc hb := maximum_with hs hc hf fun y hy _ _ _ => hb y hy

/-! ## Analyticity and harmonic calculus -/

omit [KernelTheory] in
/-- On a harmonic ball we have all the jets needed for power series
expansion at the center on a smaller ball. -/
public theorem interiorJets [HarmInterior] (hr : 0 < r) (hf : IsHarmonicOn f (ball x r)) :
    ∃ B, ∀ k, JetBoundOn k 1 (r / 4 / harmC) f (ball x (r / 4 / harmC)) B := by
  have hs : closedBall x (r / 4 + r / 4) ⊆ ball x r := closedBall_subset_ball (by linarith)
  obtain ⟨A, hb⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((continuous hf).mono hs)
  have hj := IsHarmonicOn.interior_ball
    (fun y hy => hf y (hs (ball_subset_closedBall hy)))
    (fun y hy => hb y (ball_subset_closedBall hy)) (by positivity) (le_refl (r / 4 + r / 4))
  have hsmall : r / 4 / harmC ≤ r / 4 :=
    div_le_self (by positivity) HarmInterior.bound.one_le
  exact ⟨_, fun k => (hj k).subset ((ball_subset_ball hsmall).trans ball_subset_closedBall)⟩

attribute [local instance] interiorEstimate

public theorem harmBasic : IsHarmonicAt.Basic where
  congr h e := ⟨h.cd2.congr_of_eventuallyEq e,
    (eventuallyEq_coordLaplacian e).trans h.coordLaplacian_eq⟩
  const a x := by
    have hp (i : Fin 3) : partialDeriv i (fun _ => a) = 0 := funext (partialDeriv_const _ _)
    exact ⟨contDiffAt_const, Eventually.of_forall fun _ => by simp [coordLaplacian, hp]⟩
  add h h' := by
    refine ⟨h.cd2.add h'.cd2, ?_⟩
    filter_upwards [h.eventually, h'.eventually] with y hf hg
    rw [coordLaplacian_add hf.cd2 hg.cd2, hf.coordLaplacian_zero, hg.coordLaplacian_zero, add_zero]
  map h L := by
    refine ⟨L.contDiff.comp_contDiffAt _ h.cd2, ?_⟩
    filter_upwards [h.eventually] with y hf
    rw [coordLaplacian_clm L hf.cd2, hf.coordLaplacian_zero, map_zero]
  rescale {E _ _ f x p r} h := by
    have ha : ContDiffAt ℝ 2 (fun y => p + r • y) x := by fun_prop
    refine ⟨h.cd2.comp x ha, ?_⟩
    filter_upwards [ha.continuousAt.eventually h.coordLaplacian_eq] with y hy
    rw [coordLaplacian_comp_smul (fun z => f (p + z)), coordLaplacian_comp_add_left, hy, smul_zero]
  analytic {E _ _ _ f x} hf := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hf.eventually
    obtain ⟨_, hj⟩ := interiorJets hr (fun _ hx => h hx)
    exact analyticAt_of_jetNorm hj (div_pos (by positivity) harmC_pos)
  grad_pot h := by
    refine ⟨contDiffAt_grad (smoothAt h) (by decide), ?_, ?_⟩
    · filter_upwards [h.eventually] with y hy
      rw [coordDivergence_grad hy.cd2, hy.coordLaplacian_zero]
    · filter_upwards [h.eventually] with y hy
      exact curl_grad hy.cd2
  fderiv_harm := fderivHarm

end

/-! ## Potential velocities -/

variable {x : R3}

theorem potDiff {v : R3 → R3} (h : IsPotentialAt v x) : DifferentiableAt ℝ v x :=
  h.cd2.differentiableAt (by decide)

public theorem potBasic : IsPotentialAt.Basic where
  congr h e := ⟨h.cd2.congr_of_eventuallyEq e,
    (eventuallyEq_diffOp (e := e) coordDivergence_op).trans h.coordDivergence_eq,
      (eventuallyEq_diffOp (e := e) curl_op).trans h.curl_eq⟩
  const a x := ⟨contDiffAt_const,
    Eventually.of_forall (coordDivergence_op.const a), Eventually.of_forall (curl_op.const a)⟩
  add h h' := by
    refine ⟨h.cd2.add h'.cd2, ?_, ?_⟩ <;>
      filter_upwards [h.eventually, h'.eventually] with y hv hw
    · rw [coordDivergence_op.add (potDiff hv) (potDiff hw),
        hv.coordDivergence_zero, hw.coordDivergence_zero, add_zero]
    · rw [curl_op.add (potDiff hv) (potDiff hw), hv.curl_zero, hw.curl_zero, add_zero]
  smul h a := by
    refine ⟨(contDiffAt_const (c := a)).smul h.cd2, ?_, ?_⟩ <;>
      filter_upwards [h.eventually] with y hv
    · rw [coordDivergence_op.const_smul, hv.coordDivergence_zero, smul_zero]
    · rw [curl_op.const_smul, hv.curl_zero, smul_zero]
  rescale {v x p r} h := by
    have ha : ContDiffAt ℝ 2 (fun y => p + r • y) x := by fun_prop
    refine ⟨h.cd2.comp x ha, ?_, ?_⟩ <;>
      filter_upwards [ha.continuousAt.eventually h.eventually] with y hy
    · rw [coordDivergence_op.comp_smul (fun z => v (p + z)),
        coordDivergence_op.comp_add_left, hy.coordDivergence_zero, smul_zero]
    · rw [curl_op.comp_smul (fun z => v (p + z)), curl_op.comp_add_left, hy.curl_zero, smul_zero]
  harm h := by
    refine ⟨h.cd2, ?_⟩
    filter_upwards [h.eventually] with y hy
    have hc := curl_curl hy.cd2
    rw [curl_op.congr hy.curl_eq, grad_op.congr hy.coordDivergence_eq,
      curl_op.const, grad_op.const] at hc
    simpa using hc.symm
  exists_harm {v x} h := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h.eventually
    let L := dotCLM (d := 3) ℝ
    have hc (y) (hy : y ∈ ball x r) : ContDiffAt ℝ 2 (L ∘ v) y :=
      L.contDiff.comp_contDiffAt y (hb hy).cd2
    have hd : DifferentiableOn ℝ (L ∘ v) (ball x r) :=
      fun y hy => ((hc y hy).differentiableAt (by decide)).differentiableWithinAt
    have hs (y) (hy : y ∈ ball x r) (u w : R3) :
        fderiv ℝ (L ∘ v) y u w = fderiv ℝ (L ∘ v) y w u := by
      rw [(L.hasFDerivAt.comp y (potDiff (hb hy)).hasFDerivAt).fderiv, ← jacobian_eq_fderiv]
      change dot (jacobian v y u) w = dot (jacobian v y w) u
      rw [← sub_eq_zero, ← dot_curl_cross, (hb hy).curl_zero]
      simp
    obtain ⟨g, hg⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
      isOpen_ball hd hs
    have he : grad g =ᶠ[𝓝 x] v := by
      filter_upwards [ball_mem_nhds x hr] with y hy
      ext i
      rw [grad_apply, partialDeriv, (hg y hy).fderiv]
      exact dot_unitVec_right _ _
    have hg2 : ContDiffAt ℝ 2 g x :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
        ⟨_, ⟨_, ball_mem_nhds x hr, hg⟩, (hc x (mem_ball_self hr)).of_le (by decide)⟩
    refine ⟨g, ⟨hg2, ?_⟩, he⟩
    filter_upwards [hg2.eventually
      (by decide), eventuallyEq_diffOp (e := he) coordDivergence_op, h.coordDivergence_eq] with y hc he hz
    rw [← coordDivergence_grad hc, he, hz]

end SolidHarmonic.HarmProof

end OAI.Analysis.Harmonic
