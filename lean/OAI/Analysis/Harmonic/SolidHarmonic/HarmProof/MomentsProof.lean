module

public import OAI.Analysis.Harmonic.SolidHarmonic.Moments
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.VectorCalculus.IntegrationByParts
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.Harmonic.SolidHarmonic.Projection
import OAI.Analysis.Harmonic.SolidHarmonic.Kelvin
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.VecDescent
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Set
open scoped Topology ContDiff

namespace SolidHarmonic.HarmProof.Moments

open VJet VJet.Moment
open scoped FastNormed FastVector FastRealJet

set_option autoImplicit false

local notation "B" => Region.ball
local notation "S" => Region.shell

variable {i d e : ℕ}

section Algebra

/-! ## Real pairing and test fields -/

def mono (i : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (1 - 2 * r ^ 2) * r ^ (2 * (i + 1))

theorem continuous_mono (i : ℕ) : Continuous (mono i) :=
  (Real.smoothTransition.continuous.comp (by fun_prop)).mul (by fun_prop)

theorem factor_neg (i : ℕ) : factor i < 0 := by
  change -(i + 1 : ℝ) * ∫ r in (0 : ℝ)..1, mono i r < 0
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) ?_
  apply intervalIntegral.integral_pos
  · exact zero_lt_one
  · exact (continuous_mono i).continuousOn
  · intro x hx
    exact mul_nonneg (Real.smoothTransition.nonneg _) (pow_nonneg hx.1.le _)
  · exact ⟨1 / 2, by norm_num,
      mul_pos (Real.smoothTransition.pos_of_pos (by norm_num)) (by positivity)⟩

theorem pairing_eq (m n : Solid (i + 1)) :
    pairing i m n = (factor i)⁻¹ * (B).gram i m n := rfl

theorem form_apply (j k : VJet d) :
    form j k = ∑ a, pairing a.val (j a) (k a) := by
  simp [form]

theorem form_scale (j k : VJet d) (r : ℝ) :
    form (scale r j) k = form j (scale r k) := by
  simp [form_apply, scale_apply]

theorem form_single (j : VJet d) (a : Fin (d + 1)) (m : Solid (a.val + 1)) :
    form j (Pi.single a m) = pairing a.val (j a) m := by
  rw [form_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ h
    rw [Pi.single_eq_of_ne h, map_zero]
  · simp

theorem form_cut_le (j : VJet d) (k : VJet e) (h : d ≤ e) :
    form (cut e j) k = form j (cut d k) := by
  rw [form_apply, form_apply]
  symm
  apply Fintype.sum_of_injective _ (Fin.castLE_injective (Nat.succ_le_succ h))
  · intro a ha
    rw [cut_apply, dite_eq_right]
    · simp
    · exact fun ha' => ha ⟨⟨_, ha'⟩, rfl⟩
  · intro a
    rw [cut_apply, dite_eq_left (by omega), cut_apply, dite_eq_left (by exact a.isLt)]
    rfl

variable [HarmTheory]

theorem pairing_comm (m n : Solid (i + 1)) : pairing i m n = pairing i n m := by
  rw [pairing_eq, pairing_eq, Region.gram_apply, Region.gram_apply, Region.pair_comm]

theorem form_comm (j k : VJet d) : form j k = form k j := by
  rw [form_apply, form_apply]
  exact Finset.sum_congr rfl fun _ _ => pairing_comm _ _

theorem form_cut (j : VJet d) (k : VJet e) :
    form (cut e j) k = form j (cut d k) := by
  rcases le_total d e with h | h
  · exact form_cut_le j k h
  rw [form_comm, ← form_cut_le _ _ h, form_comm]

theorem form_invertible (d) : (form (d := d)).IsInvertible := by
  apply dual_invertible
  intro j k h
  funext a
  apply (B).gram_injective
  refine ContinuousLinearMap.ext fun m => ?_
  apply mul_left_cancel₀ (inv_ne_zero (factor_neg a.val).ne)
  rw [← pairing_eq, ← pairing_eq, ← form_single, ← form_single, h]

end Algebra

section

/-! ### The test fields -/

variable (r : Region)

def testL (d : ℕ) (x : R3) : VJet d →L[ℝ] R3 :=
  ∑ i, (gradCoeff i).comp (form.flip (r.kernel d x (unitVec i)))

def test (j : VJet d) (x : R3) : R3 := testL r d x j

theorem dot_test (j : VJet d) (x v) :
    dot (test r j x) v = form j (r.kernel d x v) := by
  conv => rhs; rw [← sum_unitVec v]
  simp [dot, test, testL, mul_comm]

theorem testL_supp (d : ℕ) : r.Supp (testL r d) := by
  intro x hx
  simp [testL, r.kernel_supp d x hx]

theorem test_supp (j : VJet d) : r.Supp (test r j) := by
  intro x hx
  simp [test, testL_supp r d x hx]

variable [HarmTheory]

theorem testL_smooth (d : ℕ) : ContDiff ℝ ∞ (testL r d) := by
  unfold testL
  refine ContDiff.sum fun a _ => contDiff_const.clm_comp ?_
  exact form.flip.contDiff.comp ((r.kernel_smooth d).clm_apply contDiff_const)

theorem test_smooth (j : VJet d) : ContDiff ℝ ∞ (test r j) :=
  (testL_smooth r d).clm_apply contDiff_const

theorem form_coeff (j : VJet d) {v} (hv : ContinuousOn v r.K) :
    form j (r.coeff d v) = ∫ x, dot (test r j x) (v x) := by
  simp_rw [dot_test]
  exact ((form j).integral_comp_comm (r.coeff_int d hv)).symm

theorem ball_single (a : Fin (d + 1)) (m : Solid (a.val + 1)) (x : R3) :
    test B (Pi.single a m) x =
      ((factor a.val)⁻¹ * (B).weight x) • m.grad x := by
  ext i
  have h := dot_test B (Pi.single a m) x (unitVec i)
  rw [form_comm, form_single, pairing_eq, Region.kernel_apply,
    ((B).gram_invertible a.val).self_apply_inverse, Region.probe_apply,
    ← dot_eq_inner] at h
  simp [mul_assoc] at h ⊢
  exact h

end

section Radial

/-! ## Ball-test potential -/

def seed (i : ℕ) (t s : ℝ) : ℝ :=
  Real.smoothTransition (1 - 2 * (t ^ 2 * s)) * t ^ (2 * (i + 1))

def profile (i : ℕ) (s : ℝ) := -(∫ t in (0 : ℝ)..1, seed i t s)

def radial (i : ℕ) (x : R3) := profile i (‖x‖ ^ 2)

theorem seed_c (i) : ContDiff ℝ ∞ (Function.uncurry (seed i)) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

theorem profile_c (i) : ContDiff ℝ ∞ (profile i) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (SpatialContDiffOn.interval_contDiffAt (cxOn_of_contDiff (seed_c i)) le_rfl univ_mem).neg

theorem radial_c (i) : ContDiff ℝ ∞ (radial i) :=
  (profile_c i).comp (contDiff_id.norm_sq ℝ)

theorem primitive (i : ℕ) (s t : ℝ) :
    t ^ (2 * (i + 1) + 1) * profile i (t ^ 2 * s) = -(∫ u in (0 : ℝ)..t, seed i u s) := by
  have h (x) : seed i (t * x) s = t ^ (2 * (i + 1)) * seed i x (t ^ 2 * s) := by
    rw [seed, seed, mul_pow, mul_pow, mul_assoc, mul_left_comm (t ^ 2)]
    ac_rfl
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u => seed i u s) t
  simp only [mul_zero, mul_one, smul_eq_mul, h, intervalIntegral.integral_const_mul] at e
  rw [← e, profile, pow_succ', mul_neg, mul_assoc]

theorem radial_ode (i : ℕ) (x : R3) :
    (2 * (i + 1) + 1 : ℝ) * radial i x + dot (grad (radial i) x) x = -(B).weight x := by
  have hc : Continuous (fun u => seed i u (‖x‖ ^ 2)) := by
    change Continuous (Function.uncurry (seed i) ∘ (fun (u : ℝ) => (u, ‖x‖ ^ 2)))
    exact (seed_c i).continuous.comp (continuous_id.prodMk continuous_const)
  have h := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 1) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg
  have hx : HasDerivAt (fun (t : ℝ) => radial i (t • x)) (fderiv ℝ (radial i) x x) 1 := by
    simpa [Function.comp_def] using
      (((radial_c i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1
        (hasDerivAt_smul (1 : ℝ) x))
  have h' := (hasDerivAt_pow (2 * (i + 1) + 1) (1 : ℝ)).mul hx
  have he (t : ℝ) : t ^ (2 * (i + 1) + 1) * radial i (t • x) =
      -(∫ u in (0 : ℝ)..t, seed i u (‖x‖ ^ 2)) := by
    rw [← primitive, radial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hu := h'.unique (h.congr_of_eventuallyEq (Eventually.of_forall he))
  rw [dot_grad_real]
  simpa [seed, Region.weight, ballWeight] using hu

theorem radial_far (i : ℕ) {x : R3} (hx : 1 ≤ ‖x‖) :
    ((i : ℝ) + 1) * radial i x = factor i * ‖x‖⁻¹ ^ (2 * (i + 1) + 1) := by
  have hiz : ∫ u in (1 : ℝ)..‖x‖, mono i u = 0 := by
    have : ∫ u in (1 : ℝ)..‖x‖, mono i u = ∫ _u in (1 : ℝ)..‖x‖, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' : 1 ≤ u := (le_min le_rfl hx).trans hu.1
      rw [mono, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]
    simpa using this
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_mono i).intervalIntegrable 0 1)
    ((continuous_mono i).intervalIntegrable 1 ‖x‖)
  rw [hiz, add_zero] at e
  have he := primitive i 1 ‖x‖
  have hu (u) : seed i u 1 = mono i u := by simp [seed, mono]
  simp only [mul_one, hu, ← e] at he
  rw [inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero _ ((zero_lt_one.trans_le hx).ne')),
    mul_assoc, mul_comm (radial i x), radial, he, mul_neg, ← neg_mul]
  rfl

variable (m : Solid (i + 1))

def potential (x : R3) := ((i : ℝ) + 1) * (radial i x * m.eval x)

def aux (x : R3) := radial i x • cross x (m.grad x)

variable [HarmTheory]

theorem potential_c : ContDiff ℝ ∞ (potential m) :=
  contDiff_const.mul ((radial_c i).mul
    (contDiff_iff_contDiffAt.mpr fun x => (m.harm_eval x).contDiffAt))

theorem aux_c : ContDiff ℝ ∞ (aux m) :=
  (radial_c i).smul (contDiff_cross contDiff_id
    (contDiff_iff_contDiffAt.mpr fun x => (m.pot_grad x).contDiffAt))

theorem curl_regular (x) :
    curl (fun x => cross x (m.grad x)) x = (-2 - (i : ℝ)) • m.grad x := by
  simpa [Region.deg] using! (B).curl_wave m (m.pot_grad x)

theorem curl_aux (x) : curl (aux m) x =
    (B).weight x • m.grad x + grad (potential m) x := by
  have hr := (radial_c i).differentiable (by simp) x
  have hm := (m.pot_grad x).cd2.differentiableAt (by norm_num)
  have hp := (m.harm_eval x).cd2.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun x => cross x (m.grad x)) x :=
    differentiableAt_cross differentiableAt_id hm
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, grad (radial i) x = c • x :=
    ⟨_, grad_radial_sq ((profile_c i).differentiable (by simp) _).hasDerivAt⟩
  unfold aux
  change _ = _ + grad (fun y => ((i : ℝ) + 1) • (radial i y * m.eval y)) x
  rw [curl_smul hr hc, curl_regular, cross_cross_right, grad_op.const_smul,
    grad_mul hr hp, m.grad_eval, ← neg_neg ((B).weight x), ← radial_ode i x, hc',
    dot_smul_left, dot_comm x, Region.dot_regular]
  module

omit [HarmTheory] in
theorem potential_far {x : R3} (hx : 1 ≤ ‖x‖) :
    potential m x = factor i • m.outer x := by
  rw [potential, ← mul_assoc, radial_far i hx, mul_assoc, m.outer_eq, smul_eq_mul]

theorem grad_potential_far {x : R3} (hx : 1 < ‖x‖) :
    grad (potential m) x = factor i • m.outerGrad x := by
  have he : potential m =ᶠ[𝓝 x] (fun y => factor i • m.outer y) := by
    filter_upwards [continuous_norm.continuousAt.eventually (le_mem_nhds hx)] with y hy
    exact potential_far m hy
  have hne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [grad_op.congr he, grad_op.const_smul, m.grad_outer hne]

theorem tendsto_potential : Tendsto (potential m) (cobounded R3) (𝓝 0) := by
  apply (show Tendsto (fun x => factor i • m.outer x) _ _ by
    simpa using m.tendsto_outer.const_smul (factor i)).congr'
  exact (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)).mono fun x hx =>
    (potential_far m hx).symm

end Radial

section Projection

/-! ## Leray projection -/

variable [KernelTheory] {f g : R3 → R3}

def proj (f : R3 → R3) := biotSavart 0 (curl f)

theorem proj_c (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (proj f) :=
  contDiff_biotSavart (contDiff_curl hf
    (by simp)) (.inr (hasCompactSupport_diffOp (hf := hc) curl_op))

theorem proj_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (hd : HasCompactSupport g) :
    proj (f + g) = proj f + proj g :=
  biotSavart_curl_add hf hg (.inr ⟨hc, hd⟩)

omit [KernelTheory] in
theorem proj_smul (c : ℝ) (f) : proj (c • f) = c • proj f := by
  have h : curl (c • f) = c • curl f := funext (curl_op.const_smul c f)
  rw [proj, proj, h, biotSavart_smul]

theorem proj_adjoint (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (hd : HasCompactSupport g) :
    ∫ x, dot (proj f x) (g x) = ∫ x, dot (f x) (proj g x) := by
  unfold proj
  rw [biotSavart_adjoint (contDiff_curl hf (k := ∞) (by simp)).continuous hg.continuous
      (hasCompactSupport_diffOp (hf := hc) curl_op) (.inr hd),
    integral_curl_dot (hf.of_le (by simp)) hc, biotSavart_curl (hg.of_le (by simp)) (.inr hd)]
  exact fun _ _ => ((contDiff_biotSavart hg (.inr hd)).of_le (by simp)).contDiffAt

theorem proj_pot (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {x}
    (hz : f =ᶠ[𝓝 x] 0) : IsPotentialAt (proj f) x := by
  refine ⟨((proj_c hf hc).of_le (by decide)).contDiffAt, ?_, ?_⟩
  · rw [proj, coordDivergence_biotSavart
      (contDiff_curl hf (by decide)) (.inr (hasCompactSupport_diffOp (hf := hc) curl_op))]
    exact Eventually.of_forall fun _ => rfl
  · have hd : coordDivergence (curl f) = 0 :=
      funext fun _ => coordDivergence_curl (hf.of_le (by decide)).contDiffAt
    rw [proj, curl_biotSavart_solenoidal
      (contDiff_curl hf (by decide)) (hasCompactSupport_diffOp (hf := hc) curl_op) hd]
    change curl f =ᶠ[𝓝 x] 0
    simpa only [curl_op.zero] using eventuallyEq_diffOp (e := hz) curl_op

theorem proj_of_potential (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {p : R3 → ℝ} (hp : ContDiff ℝ ∞ p) (hb : Tendsto p (cobounded R3) (𝓝 0))
    (hd : coordDivergence (f + grad p) = 0) :
    proj f = f + grad p := by
  have hp2 := hp.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have hl : coordLaplacian (-p) = coordDivergence f := by
    funext x
    change coordLaplacian (fun y => -p y) x = _
    rw [coordLaplacian_neg]
    have := congrFun hd x
    rw [coordDivergence_op.add_pi (hf.differentiable (by simp) x)
      ((contDiff_grad hp (k := ∞) (by simp)).differentiable (by simp) x),
      coordDivergence_grad hp2.contDiffAt, Pi.zero_apply] at this
    linarith
  have h : HasCompactSupport (coordLaplacian (-p)) := hl ▸
    (hasCompactSupport_diffOp (hf := hc)) coordDivergence_op
  rw [proj, biotSavart_curl (hf.of_le (by simp)) (.inr hc),
    curl_biotSavart_zero_radius (hf.of_le (by simp)) hc, ← hl,
    newtonianPotential_coordLaplacian_of_decay (f := -p) hp2.neg h (by simpa using! hb.neg), neg_neg]

variable [HarmTheory]

theorem proj_ball_single (a : Fin (d + 1)) (m : Solid (a.val + 1)) {x : R3}
    (hx : 1 < ‖x‖) :
    proj (test B (Pi.single a m)) x = m.outerGrad x := by
  let A := factor a.val
  let j : VJet d := Pi.single a m
  let f := A • test B j
  have hn : A ≠ 0 := (factor_neg _).ne
  have hf : ContDiff ℝ ∞ f := contDiff_const.smul (test_smooth B j)
  have hc : HasCompactSupport f :=
    (test_supp B j).compact.smul_left (f := fun _ => A)
  have e (y) : f y = (B).weight y • m.grad y := by
    simp only [f, j, A, Pi.smul_apply]
    rw [ball_single, smul_smul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have he : f + grad (potential m) = curl (aux m) := by
    funext y
    rw [curl_aux, Pi.add_apply, e]
  have hd : coordDivergence (f + grad (potential m)) = 0 := by
    rw [he]
    exact funext fun _ => coordDivergence_curl ((aux_c m).of_le (by decide)).contDiffAt
  apply (smul_right_inj hn).mp
  rw [← Pi.smul_apply, ← proj_smul, proj_of_potential hf hc (potential_c m)
    (tendsto_potential m) hd, Pi.add_apply, e,
    Region.ball_zero ((by norm_num : (3 : ℝ) / 4 ≤ 1).trans hx.le), zero_smul, zero_add,
    grad_potential_far m hx]

theorem proj_ball (j : VJet d) {x : R3} (hx : 1 < ‖x‖) :
    proj (test B j) x = j.outer x := by
  rw [← Finset.univ_sum_single j]
  refine Finset.sum_induction_nonempty _
    (fun p : VJet d => proj (test B p) x = p.outer x) ?_ Finset.univ_nonempty ?_
  · intro p q hp hq
    have e : test B (p + q) = test B p + test B q := funext fun _ => map_add _ _ _
    rw [e, proj_add (test_smooth B p) (test_smooth B q)
      (test_supp B p).compact (test_supp B q).compact, Pi.add_apply, hp, hq]
    exact (map_add (outerL x) p q).symm
  · intro a _
    rw [outer_single, proj_ball_single _ _ hx]

theorem reciprocal (r s : Region) (j : VJet d) (k : VJet e) :
    form j (r.coeff d (proj (test s k))) = form k (s.coeff e (proj (test r j))) := by
  have hf := test_smooth r j
  have hg := test_smooth s k
  have hc := (test_supp r j).compact
  have hd := (test_supp s k).compact
  rw [form_coeff _ _ (proj_c hg hd).continuous.continuousOn,
    form_coeff _ _ (proj_c hf hc).continuous.continuousOn, ← proj_adjoint hf hg hc hd]
  simp_rw [dot_comm _ (test s k _)]

variable [HarmFrame]

theorem fit_proj_shell (k : VJet e) (d) : fit d (proj (test S k)) = cut d k := by
  refine (form_invertible d).injective (ContinuousLinearMap.ext fun j => ?_)
  rw [form_comm]
  have h : EqOn (proj (test B j)) j.outer (S).K :=
    fun _ hx => proj_ball j (Region.shell_bounds hx).1
  change form j ((B).coeff _ _) = _
  rw [reciprocal, (S).coeff_congr e h]
  change form k (readOut e j.outer) = _
  rw [readOut_outer, form_cut]

omit [KernelTheory] in
theorem eq_of_fit (hf : IsPotentialOn f (ball 0 1)) (hg : IsPotentialOn g (ball 0 1))
    (he : ∀ d, fit d f = fit d g) : EqOn f g (ball 0 1) := by
  have h0 : (0 : R3) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hd d : iteratedFDeriv ℝ d f 0 = iteratedFDeriv ℝ d g 0 := by
    rw [← deriv_taylor d (hf _ h0) le_rfl, ← deriv_taylor d (hg _ h0) le_rfl,
      ← fit_taylor _ hf, ← fit_taylor _ hg, he d]
  refine hf.harm.analytic.eqOn_of_preconnected_of_eventuallyEq hg.harm.analytic
    (convex_ball _ _).isPreconnected h0 ?_
  obtain ⟨_, _, hp⟩ := hf.harm.analytic _ h0
  obtain ⟨_, _, hq⟩ := hg.harm.analytic _ h0
  filter_upwards [eball_mem_nhds _ hp.r_pos, eball_mem_nhds _ hq.r_pos] with x h1 h2
  have h := hp.hasSum_iteratedFDeriv h1
  simp only [hd] at h
  simpa using h.unique (hq.hasSum_iteratedFDeriv h2)

theorem proj_shell (j : VJet d) {x : R3} (hx : ‖x‖ < 1) :
    proj (test S j) x = j.eval x := by
  have h : IsPotentialOn (proj (test S j)) (ball 0 1) := by
    refine fun y hy => proj_pot (test_smooth S j) (test_supp S j).compact ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact test_supp S j z (Region.shell_zero
      (.inl ((mem_ball_zero_iff.mp hz).le.trans (by norm_num))))
  exact eq_of_fit h (fun y _ => j.pot_eval y)
    (fun e => by rw [fit_proj_shell, fit_eval]) (mem_ball_zero_iff.mpr hx)

end Projection

/-! ## Col transfer -/

open AsymptoticField
open scoped FastNormed FastVector FastRealJet FastCol FastVJet
variable [Scale]

open ColCoords in
/-- Duality on real jets detects the norm of sharp jets too. -/
theorem norm_detect [HarmTheory] (k : Col (VJet d)) :
    ∃ j, ‖cform (fixed j) k‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  have hw : Finset.univ (α := Idx (VJet d)) |>.Nonempty := by
    by_contra h
    exact hk (by rw [← sum_coord k, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty])
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hw
    (fun i => coord i k • unit i)
  rw [sum_coord, norm_smul] at hi
  obtain ⟨j, hj⟩ := (form_invertible d).surjective (pull i)
  have he : cform (fixed j) k = coord i k :=
    (represents_cform (represents_fixed j) (represents_reprSeq k)).eq_pt
      (represents_coord (represents_reprSeq k) i)
      fun _ => by rw [hj]
  refine ⟨j, ?_⟩
  rw [he]
  exact (norm_coord_le i k).antisymm
    (hi.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unit i)))

theorem cform_cscale [HarmColShift] (p q : Col (VJet d)) (r) :
    cform (cscale r p) q = cform p (cscale r q) :=
  (represents_cform (represents_cscale (represents_reprSeq r) (represents_reprSeq p))
    (represents_reprSeq q)).eq_pt
    (represents_cform (represents_reprSeq p)
      (represents_cscale (represents_reprSeq r) (represents_reprSeq q)))
    fun _ => form_scale _ _ _

/-- Covariance under translation and dilation. -/
theorem affine [NearlyInternal.ColKernelTheory]
    {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f) (hc : BoundedSupport f)
    (p : AsymptoticVector3) {b : 𝓡} (hb : b ≠ 0) :
    let g x := f (p + b • x)
    Regular g ∧ BoundedSupport g ∧ NearlyInternal.cLeray g =
      fun x => NearlyInternal.cLeray f (p + b • x) := by
  intro g
  have hr : Regular (fun x : AsymptoticVector3 => p + b • x) := by fun_prop
  have h : Tendsto (fun x : AsymptoticVector3 => p + b • x)
    (cobounded AsymptoticVector3) (cobounded AsymptoticVector3) := by
    refine (tendsto_const_add_cobounded p).comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul]
    exact tendsto_norm_cobounded_atTop.const_mul_atTop (norm_pos_iff.mpr hb)
  have rg : Regular g := hf.after hr
  have cg : BoundedSupport g :=
    BoundedSupport.iff_isBounded.mpr (h hc.isBounded)
  refine ⟨rg, cg, ?_⟩
  rw [← NearlyInternal.cBs_ccurl rg cg]
  symm
  apply NearlyInternal.eq_cBs ((NearlyInternal.cLeray_op.reg hf hc).after hr) _ _ (cg.ccurl _)
  · rw [← NearlyInternal.cBs_ccurl hf hc]
    exact (NearlyInternal.cBs_tendsto (hf.ccurl uniqueDiffOn_univ) (hc.ccurl _)).comp h
  · funext x
    rw [cdiv_on_affine, NearlyInternal.cdiv_cLeray hf hc, Pi.zero_apply, Pi.zero_apply, smul_zero]
  · funext x
    unfold g
    rw [ccurl_on_affine, ccurl_on_affine, NearlyInternal.ccurl_cLeray hf hc]

/-! ### Descent of the test field -/

variable (s : Region) {j₀ : RepresentativeSequence (VJet d)}

def reader : Region → Reader
  | B => Reader.ball
  | S => Reader.shell

omit [Scale] in
theorem kernel_eq : (reader s).realKernel d = s.kernel d := by
  cases s <;> rfl

theorem tame_testL [HarmTheory] (d) (x : RepresentativeSequence R3) :
    TameAt (fun _ => testL s d) x where
  contDiffAt k := .of_forall fun _ =>
    ((testL_smooth s d).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  poly k := by
    obtain ⟨C, hC⟩ := ((testL_supp s d).compact.iteratedFDeriv k).exists_bound_of_continuous
      ((testL_smooth s d).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    exact (PolyGrowth.const C).mono (.of_forall fun _ => (hC _).trans (le_abs_self _))

theorem curl_support : NearlyInternal.Conv.PolySupport (fun i => curl (test s (j₀ i))) := by
  obtain ⟨C, hC⟩ := s.compact.isBounded.subset_closedBall 0
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp (PolyGrowth.const C)
  refine ⟨a, ha.mono fun i hi x hx => ?_⟩
  have hs : tsupport (test s (j₀ i)) ⊆ s.K :=
    closure_mono (fun y => mt (test_supp s (j₀ i) y))
  exact closedBall_subset_closedBall ((le_abs_self C).trans hi)
    (hC (hs (curl_op.tsupport_subset (subset_tsupport _ hx))))

variable {j : Col (VJet d)} {o : AsymptoticVector3}
  {r : 𝓡} {m : AsymptoticVector3 → AsymptoticVector3}

theorem shell_support (hs : ∀ y, m y ≠ 0 → ‖y - o‖ < ‖r‖) :
    BoundedSupport m :=
  BoundedSupport.iff_isBounded.mpr (isBounded_ball.subset
    (fun y hy => mem_ball_iff_norm.mpr (hs y hy)))

/-! ### Reader formula at the access scale -/

def opposite : Region → Col (VJet d) → AsymptoticVector3 → AsymptoticVector3
  | B => couter
  | S => ceval

def oppositeZone (s : Region) (r : 𝓡) (x : AsymptoticVector3) : Prop :=
  match s with
  | B => ‖r‖ < ‖x‖
  | S => ‖x‖ < ‖r‖

theorem zone_scale {x} (hx : oppositeZone s r x) (hr : 0 < r) :
    oppositeZone s 1 (r⁻¹ • x) := by
  have hn := norm_pos_iff.mpr hr.ne'
  cases s <;> simp [oppositeZone, norm_smul, inv_mul_lt_iff₀ hn, lt_inv_mul_iff₀ hn] at * <;>
    assumption

variable [HarmTheory] [HarmFrame] [KernelTheory] [HarmCol]

theorem represents_opposite (hj : Represents j₀ j) {x₀ x} (hx : VRep x₀ x)
    (hz : oppositeZone s 1 x) :
    VRep (fun i => proj (test s (j₀ i)) (x₀ i)) (opposite s j x) := by
  cases s with
  | ball =>
    have h : 1 < clen x := col_lt (clen_nonneg _) (by rw [norm_clen]; exact hz)
    have hn : x ≠ 0 := by rintro rfl; norm_num at h
    exact (represents_couter hj hx hn).congr ((Represents.one.lt hx.clen h).mono fun i hi =>
      (proj_ball _ hi).symm)
  | shell =>
    have h : clen x < 1 := col_lt zero_le_one (by rw [norm_clen]; exact hz)
    exact (represents_ceval hj hx).congr ((hx.clen.lt Represents.one h).mono fun i hi =>
      (proj_shell _ hi).symm)

variable [NearlyInternal.ColKernelTheory]

/-- Sharp test field. Readings are pairings against this field;
on the other side, its projection gives exactly the velocity multipole. -/
theorem ctest (j : Col (VJet d)) :
    ∃ g : AsymptoticVector3 → AsymptoticVector3, Regular g ∧ BoundedSupport g ∧
      (∀ y v, g y ⬝ᵥ v = cform j ((reader s).kernel d y v)) ∧
      ∀ x, oppositeZone s 1 x → NearlyInternal.cLeray g x = opposite s j x := by
  let f i := test s (reprSeq j i)
  have tame : TameOn f (univ : Set (CEu 3)) :=
    fun _ _ _ _ => (tame_testL s d _).clm_apply (TameAt.const (represents_reprSeq j).poly)
  obtain ⟨g, hg⟩ : ∃ g, SMVOn f g univ := tame.exists_sMRepOn (CEu 3)
  have rd (y v) : g y ⬝ᵥ v = cform j ((reader s).kernel d y v) := by
    obtain ⟨_, hy⟩ := VRep.exists_rep y
    obtain ⟨_, hv⟩ := VRep.exists_rep v
    exact ((hg.rep trivial hy).dot hv).eq_pt
      (represents_cform (represents_reprSeq j) ((reader s).represents_kernel d hy hv)) fun i => by
        rw [kernel_eq]; exact dot_test ..
  have hc : BoundedSupport g := by
    refine ⟨1, fun y hy => ?_⟩
    ext i
    rw [← dotProduct_asymptoticUnitVec (g y) i, rd, (reader s).support d hy]
    simp
  refine ⟨g, hg.regMax, hc, rd, fun x hx => ?_⟩
  have h : NearlyInternal.Conv.SpatialRepVec (fun i => curl (f i)) (ccurl univ g) :=
    fun _ _ _ hz => (hg.curl isOpen_univ).rep trivial hz
  have hf : Ev i, Continuous (curl (f i)) :=
    .of_forall fun _ => (contDiff_curl (test_smooth s _) (k := 0) (by simp)).continuous
  rw [← NearlyInternal.cBs_ccurl hg.regMax hc]
  obtain ⟨_, rx⟩ := VRep.exists_rep x
  exact VRep.eq (NearlyInternal.cBs_rep h (curl_support s) hf trivial rx)
    (represents_opposite s (represents_reprSeq j) rx hx)

theorem moment (j : Col (VJet d)) (hm : Regular m) (hc : BoundedSupport m)
    (hr : 0 < r) (hs : ∀ y, m y ≠ 0 → oppositeZone s r (y - o)) :
    cform j ((reader s).apply d (fun x => NearlyInternal.cLeray m (o + r • x))) =
      r⁻¹ ^ 3 * spaceIntegral (fun y => opposite s j (r⁻¹ • (y - o)) ⬝ᵥ m y) := by
  obtain ⟨g, hg, hgc, rd, hp⟩ := ctest s j
  let f y := g (r⁻¹ • (y - o))
  obtain ⟨hf, hfc, he⟩ : Regular f ∧ BoundedSupport f ∧
      NearlyInternal.cLeray f = (fun y => NearlyInternal.cLeray g (r⁻¹ • (y - o))) := by
    unfold f
    simpa only [sub_eq_neg_add, smul_add] using affine hg hgc (r⁻¹ • (-o)) (inv_ne_zero hr.ne')
  have e : (fun y => NearlyInternal.cLeray f y ⬝ᵥ m y) =
      (fun y => opposite s j (r⁻¹ • (y - o)) ⬝ᵥ m y) := funext fun y => by
    by_cases hy : m y = 0
    · simp [hy]
    · simp only [he, hp _ (zone_scale s (hs y hy) hr)]
  have hv := NearlyInternal.cLeray_op.reg hm hc
  have hw : NearlyInternalOn (fun x => NearlyInternal.cLeray m (o + r • x)) (reader s).domain :=
    hv.ni.after (by fun_prop)
  rw [← e, NearlyInternal.cLeray_adjoint hf hm hfc hc, ← smul_eq_mul,
    spaceIntegral_dilate (NearlyInternal.spaceable_dot hf hv hfc) o hr,
    Reader.apply_eq, ← spaceIntegral_clm ((reader s).space d hw)]
  refine congrArg _ (funext fun x => ?_)
  unfold f
  rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_smul, rd, add_sub_cancel_left,
    inv_smul_smul₀ hr.ne']

end SolidHarmonic.HarmProof.Moments

public section
namespace SolidHarmonic.HarmProof
open AsymptoticField VJet Moments
open scoped FastNormed FastVector FastRealJet FastCol FastVJet

theorem moments [KernelTheory] [NearlyInternal.ColKernelTheory] [HarmTheory] [HarmFrame]
    [HarmCol] [HarmColShift] : HarmMomentTheory where
  exists_norm_cform := norm_detect
  cin_form {_} {m} hm hc {r R} hr hR {o} hs {d} j := by
    have h := moment .ball (cscaleOut (r / R) j) hm hc hr hs
    have he (x : AsymptoticVector3) : opposite .ball (cscaleOut (r / R) j)
      (r⁻¹ • x) = couter j (R⁻¹ • x) := by
      rw [opposite, couter_cscaleOut _ (div_pos hr hR), smul_smul,
        show r / R * r⁻¹ = R⁻¹ by field_simp]
    simp_rw [he] at h
    rw [cscaleOut, inv_div, smul_apply, map_smul,
      smul_apply, smul_eq_mul, cform_cscale] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 (div_pos hR hr).ne')
    refine h.trans ?_
    rw [← mul_assoc, ← mul_pow, show R / r * R⁻¹ = r⁻¹ by field_simp]

  cout_form {_} {m} hm {r R} hr hR {o} hs {d} j := by
    have h := moment .shell (cscale (r / R) j) hm (shell_support hs) hr hs
    have he (x : AsymptoticVector3) : opposite .shell (cscale (r / R) j)
      (r⁻¹ • x) = ceval j (R⁻¹ • x) := by
      rw [opposite, ceval_cscale, smul_smul, show r / R * r⁻¹ = R⁻¹ by field_simp]
    simp_rw [he] at h
    rw [cout, cscaleOut, inv_div, smul_apply, map_smul, smul_eq_mul,
      ← cform_cscale]
    refine (congrArg ((r / R) ^ 3 * ·) h).trans ?_
    rw [← mul_assoc, ← mul_pow, show r / R * r⁻¹ = R⁻¹ by field_simp]

end SolidHarmonic.HarmProof

end

end

end OAI.Analysis.Harmonic
