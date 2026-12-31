module

import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.Cplx.CplxLinear

/-!
# Complexification of real analytic functions

For a function between two real normed spaces with Banach target, the canonical extension
(`Cplx.extend`) is holomorphic at every real point where the function is analytic
(`AnalyticAt.extend`). We use the multilinear extension estimate to transfer local power
series, at the cost of halving the radius.

If given an extension to a ball about a real point, it agrees with the canonical extension
on the whole ball (`extend_eqOn_ball`). This uniqueness (also at germs) and our differentiation
lemmas work without completeness.

Finally for a holomorphic map already on a complexification with values in any complex normed
space we relate iterated derivatives to those of the restriction to a parallel real slice.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section

open Filter Set Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace Cplx

variable {E F G X ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  {x : E} {z : Cplx E} {f f' : E → F} {g : Cplx E → Cplx F} {r : ℝ}

/-! ## Uniqueness -/

-- Exactness on real points propagates into a complex neighborhood: for all z
-- sufficiently close to x, apply uniqueness on a line from its real part.
private theorem unique_aux {g g' : Cplx E → X}
    (ha : ∀ᶠ z in 𝓝 (ofReal x), AnalyticAt ℂ g z ∧ AnalyticAt ℂ g' z)
    (h : ∀ᶠ y in 𝓝 x, g (ofReal y) = g' (ofReal y)) :
    g =ᶠ[𝓝 (ofReal x)] g' := by
  let L (z : Cplx E) (t : ℂ) := ofReal z.re + t • ofReal z.im
  have hc : Continuous (Function.uncurry L) :=
    (continuous_ofReal.comp (reL.continuous.comp continuous_fst)).add
      (continuous_snd.smul (continuous_ofReal.comp (imL.continuous.comp continuous_fst)))
  have hL : ∀ᶠ z in 𝓝 (ofReal x), ∀ t ∈ closedBall 0 1,
      AnalyticAt ℂ g (L z t) ∧ AnalyticAt ℂ g' (L z t) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t _
    have hh := hc.tendsto (ofReal x, t)
    rw [show Function.uncurry L (ofReal x, t) = ofReal x by
      simp [Function.uncurry, L]] at hh
    exact hh.eventually ha
  filter_upwards [hL, (reL.continuous.tendsto (ofReal x)).eventually h.eventually_nhds]
    with z ha he
  have hℓ (t : ℂ) : AnalyticAt ℂ (L z) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  suffices hs : EqOn (g ∘ L z) (g' ∘ L z) (closedBall 0 1) by
    simpa [L] using hs (show Complex.I ∈ closedBall 0 1 by simp)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun t ht => (ha t ht).1.comp (hℓ _)) (fun t ht => (ha t ht).2.comp (hℓ _))
    (convex_closedBall _ _).isPreconnected (mem_closedBall_self zero_le_one) ?_
  have h₀ : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => Complex.ofReal_ne_zero.mpr h)
  apply h₀.frequently
  apply Eventually.frequently
  have hc' : Tendsto (fun t : ℝ => z.re + t • z.im) (𝓝[≠] 0) (𝓝 z.re) := by
    have hc' : Continuous (fun t : ℝ => z.re + t • z.im) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simpa only [Function.comp_apply, L, Complex.coe_smul, ofReal_add, ofReal_smul]
    using hc'.eventually he

/-- Identity principle at a point of the real locus. -/
theorem eventuallyEq_ofReal {g g' : Cplx E → X}
    (hg : AnalyticAt ℂ g (ofReal x)) (hg' : AnalyticAt ℂ g' (ofReal x))
    (h : ∀ᶠ y in 𝓝 x, g (ofReal y) = g' (ofReal y)) :
    g =ᶠ[𝓝 (ofReal x)] g' := by
  -- Pass to completion so analyticity implies analyticity nearby.
  let i : X →L[ℂ] UniformSpace.Completion X := UniformSpace.Completion.toComplL
  have he : i ∘ g =ᶠ[𝓝 (ofReal x)] i ∘ g' :=
    unique_aux ((((i.analyticAt _).comp hg).eventually_analyticAt).and
      ((i.analyticAt _).comp hg').eventually_analyticAt)
      (h.mono fun _ e => congrArg i e)
  exact he.mono fun _ e => UniformSpace.Completion.coe_injective X e

theorem eqOn_ofReal {g g' : Cplx E → X} {s : Set (Cplx E)}
    (hg : AnalyticOnNhd ℂ g s) (hg' : AnalyticOnNhd ℂ g' s)
    (hs : IsPreconnected s) (hx : ofReal x ∈ s)
    (h : ∀ᶠ y in 𝓝 x, g (ofReal y) = g' (ofReal y)) :
    EqOn g g' s :=
  hg.eqOn_of_preconnected_of_eventuallyEq hg' hs hx
    (eventuallyEq_ofReal (hg _ hx) (hg' _ hx) h)

/-- The canonical extension agrees with any given extension up the vertical segment. -/
theorem Continues.eq (h : Continues f g z) : extend f z = g z := by
  obtain ⟨g', h', he⟩ := extend_spec ⟨g, h⟩
  exact he.trans <| eqOn_ofReal h'.analytic h.analytic (convex_segment ..).isPreconnected
    (left_mem_segment ..) ((h'.agrees.and h.agrees).mono fun _ a => a.1.trans a.2.symm)
    (right_mem_segment ..)

/-- Identification of the canonical extension on a ball. -/
theorem extend_eqOn_ball (hg : AnalyticOnNhd ℂ g (ball (ofReal x) r))
    (h : ∀ y ∈ ball x r, g (ofReal y) = ofReal (f y)) :
    EqOn (extend f) g (ball (ofReal x) r) := by
  intro z hz
  have hz' : z.re ∈ ball x r := lt_of_le_of_lt (dist_re_le z (ofReal x)) hz
  exact Continues.eq
    ⟨hg.mono ((convex_ball _ _).segment_subset (ofReal_mem_ball.mpr hz') hz),
      mem_of_superset (isOpen_ball.mem_nhds hz') h⟩

theorem extend_eq (hg : AnalyticOnNhd ℂ g univ)
    (h : ∀ y, g (ofReal y) = ofReal (f y)) :
    extend f = g :=
  funext fun _ => Continues.eq
    ⟨hg.mono (subset_univ _), Eventually.of_forall h⟩

theorem Continues.eventuallyEq [CompleteSpace F] (h : Continues f g z) :
    extend f =ᶠ[𝓝 z] g := by
  have hc : Continuous (fun p : Cplx E × ℝ =>
      (1 - p.2) • ofReal p.1.re + p.2 • p.1) :=
    ((continuous_const.sub continuous_snd).smul
      (continuous_ofReal.comp (reL.continuous.comp continuous_fst))).add
      (continuous_snd.smul continuous_fst)
  have ha := h.analytic
  rw [segment_eq_image] at ha
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ g ((1 - t) • ofReal w.re + t • w) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (hc.tendsto _).eventually (ha _ ⟨t, ht, rfl⟩).eventually_analyticAt
  filter_upwards [h₁, (reL.continuous.tendsto z).eventually h.agrees.eventually_nhds]
    with w ha he
  apply Continues.eq
  refine ⟨?_, he⟩
  rw [segment_eq_image]
  rintro _ ⟨t, ht, rfl⟩
  exact ha t ht

theorem Continues.analyticAt [CompleteSpace F] (h : Continues f g z) :
    AnalyticAt ℂ (extend f) z :=
  (h.analytic _ (right_mem_segment ..)).congr h.eventuallyEq.symm

theorem extend_eventuallyEq [CompleteSpace F] (hg : AnalyticAt ℂ g (ofReal x))
    (h : ∀ᶠ y in 𝓝 x, g (ofReal y) = ofReal (f y)) :
    extend f =ᶠ[𝓝 (ofReal x)] g := by
  apply Continues.eventuallyEq
  exact ⟨by simpa [AnalyticOnNhd] using hg, h⟩

/-! ## Existence around real points -/

theorem analyticAt_of_extend (h : AnalyticAt ℂ (extend f) (ofReal x)) :
    AnalyticAt ℝ f x := by
  have hc := (reL.analyticAt _).comp (h.restrictScalars.comp (ofRealL.analyticAt x))
  exact hc.congr (Eventually.of_forall fun y => congrArg re (extend_ofReal f y))

theorem analyticOnNhd_of_extend
    (h : AnalyticOnNhd ℂ (extend f) (ball (ofReal x) r)) :
    AnalyticOnNhd ℝ f (ball x r) :=
  fun _ hy => analyticAt_of_extend (h _ (ofReal_mem_ball.mpr hy))

/-- Real analytic functions have holomorphic extensions. -/
theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.extend [CompleteSpace F] (hf :
    AnalyticAt ℝ f x) :
    AnalyticAt ℂ (extend f) (ofReal x) := by
  obtain ⟨p, hp⟩ := hf
  let q : FormalMultilinearSeries ℂ (Cplx E) (Cplx F) := fun n => mapMulti (p n)
  have hq : 0 < q.radius := by
    obtain ⟨r, h₀, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
    obtain ⟨C, -, h⟩ := p.norm_mul_pow_le_of_lt_radius hr
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (half_pos (ENNReal.coe_pos.mp h₀)))
      (q.le_radius_of_bound C (fun n => ?_))
    refine (mul_le_mul_of_nonneg_right (norm_mapMulti_le (p n))
      (pow_nonneg (NNReal.coe_nonneg _) n)).trans ?_
    rw [mul_comm _ ‖p n‖, mul_assoc, ← mul_pow, NNReal.coe_div, NNReal.coe_ofNat, mul_div_cancel₀]
    exact h n
    exact two_ne_zero
  have hg : AnalyticAt ℂ (fun z => q.sum (z - ofReal x)) (ofReal x) :=
    (q.hasFPowerSeriesOnBall hq).analyticAt.fun_comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self _)
  refine hg.congr (extend_eventuallyEq hg ?_).symm
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  rw [← ofReal_sub]
  exact ((ofRealL.hasSum hy).congr_fun (fun n =>
    mapMulti_ofReal (p n) (fun _ => y - x))).tsum_eq

theorem analyticAt_extend_iff [CompleteSpace F] :
    AnalyticAt ℂ (extend f) (ofReal x) ↔ AnalyticAt ℝ f x :=
  ⟨analyticAt_of_extend, AnalyticAt.extend⟩

/-! ## Compatibility -/

theorem extend_prodMk {g : E → G}
    (hf : AnalyticOnNhd ℂ (extend f) (ball (ofReal x) r))
    (hg : AnalyticOnNhd ℂ (extend g) (ball (ofReal x) r)) :
    EqOn (extend (fun y => (f y, g y)))
      (fun z => prodEquiv.symm (extend f z, extend g z)) (ball (ofReal x) r) :=
  extend_eqOn_ball
    ((prodEquiv (E := F) (F := G)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_analyticOnNhd
      (hf.prod hg))
    (fun _ _ => by rw [extend_ofReal, extend_ofReal]; rfl)

theorem extend_pi {V : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {f : E → ∀ i, V i}
    (hf : ∀ i, AnalyticOnNhd ℂ (extend (fun y => f y i)) (ball (ofReal x) r)) :
    EqOn (extend f)
      (fun z => (piEquiv V).symm (fun i => extend (fun y => f y i) z))
      (ball (ofReal x) r) := by
  apply extend_eqOn_ball
  · exact (piEquiv V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_analyticOnNhd
      (AnalyticOnNhd.pi hf)
  intro y _
  simp only [extend_ofReal]
  rfl

theorem extend_comp {g : F → G}
    (hf : AnalyticOnNhd ℂ (extend f) (ball (ofReal x) r))
    (hg : ∀ z ∈ ball (ofReal x) r, AnalyticAt ℂ (extend g) (extend f z)) :
    EqOn (extend (g ∘ f)) (extend g ∘ extend f) (ball (ofReal x) r) :=
  extend_eqOn_ball (fun z hz => (hg z hz).comp (hf z hz))
    (fun _ _ => by simp)

theorem extend_clm (A : E →L[ℝ] F) : extend A = Cplx.map A :=
  extend_eq (fun _ _ => (Cplx.map A).analyticAt _) (map_ofReal A)

/-! ## Derivatives -/

theorem fderiv_extend_ofReal (h : DifferentiableAt ℂ (extend f) (ofReal x)) :
    fderiv ℂ (extend f) (ofReal x) = Cplx.map (fderiv ℝ f x) := by
  have he : extend f ∘ ofReal = ofRealL ∘ f := funext (extend_ofReal f)
  have hc := (h.hasFDerivAt.restrictScalars ℝ).comp x ofRealL.hasFDerivAt
  rw [he] at hc
  have hd : DifferentiableAt ℝ f x := (reL.hasFDerivAt.comp x hc).differentiableAt
  have he' := hc.unique (ofRealL.hasFDerivAt.comp x hd.hasFDerivAt)
  apply clm_ext
  intro y
  rw [map_ofReal]
  exact DFunLike.congr_fun he' y

private theorem analytic_deriv (h : AnalyticOnNhd ℂ (extend f) (ball (ofReal x) r)) :
    AnalyticOnNhd ℂ (fun z => (clmEquiv (E := E) (F := F)).symm (fderiv ℂ (extend f) z))
      (ball (ofReal x) r) :=
  (clmEquiv (E := E) (F := F)).symm.toContinuousLinearMap.comp_analyticOnNhd
    (h.fderiv_of_isOpen isOpen_ball)

theorem extend_fderiv (h : AnalyticOnNhd ℂ (extend f) (ball (ofReal x) r)) :
    EqOn (extend (fderiv ℝ f)) (fun z => (clmEquiv (E := E) (F := F)).symm (fderiv ℂ (extend f) z))
      (ball (ofReal x) r) := by
  apply extend_eqOn_ball (analytic_deriv h)
  intro y hy
  rw [fderiv_extend_ofReal (h _ (ofReal_mem_ball.mpr hy)).differentiableAt, clmEquiv_symm_map]

theorem analyticOnNhd_extend_fderiv
    (h : AnalyticOnNhd ℂ (extend f) (ball (ofReal x) r)) :
    AnalyticOnNhd ℂ (extend (fderiv ℝ f)) (ball (ofReal x) r) :=
  (analytic_deriv h).congr isOpen_ball (extend_fderiv h).symm

variable {n : ℕ}

private theorem iter_comp {g : F → G} (A : E →L[ℝ] F)
    (h : ContDiffAt ℝ n g (A x)) (v : Fin n → E) :
    iteratedFDeriv ℝ n (g ∘ A) x v = iteratedFDeriv ℝ n g (A x) (A ∘ v) := by
  obtain ⟨s, hs, ho, hx⟩ := _root_.eventually_nhds_iff.mp (h.eventually (by simp))
  have h' : ContDiffOn ℝ n g s := fun y hy => (hs y hy).contDiffWithinAt
  have ht := ho.preimage A.continuous
  rw [← iteratedFDerivWithin_of_isOpen n ho hx,
    ← iteratedFDerivWithin_of_isOpen n ht (mem_preimage.mpr hx),
    A.iteratedFDerivWithin_comp_right h' ho.uniqueDiffOn ht.uniqueDiffOn hx le_rfl]
  rfl

private theorem iter_real {g : Cplx E → X} (h : ContDiffAt ℂ n g (ofReal x))
    (v : Fin n → E) :
    iteratedFDeriv ℝ n (g ∘ ofReal) x v =
      iteratedFDeriv ℂ n g (ofReal x) (ofReal ∘ v) := by
  refine (iter_comp ofRealL (h.restrict_scalars ℝ) v).trans ?_
  exact (DFunLike.congr_fun (h.restrictScalars_iteratedFDeriv (𝕜 := ℝ)) (ofReal ∘ v)).symm

theorem iteratedFDeriv_extend_ofReal_apply
    (h : ContDiffAt ℂ n (extend f) (ofReal x)) (v : Fin n → E) :
    iteratedFDeriv ℂ n (extend f) (ofReal x) (ofReal ∘ v) =
      ofReal (iteratedFDeriv ℝ n f x v) := by
  have he : extend f ∘ ofReal = ofRealL ∘ f := funext (extend_ofReal f)
  have hd := (h.restrict_scalars ℝ).comp x ofRealL.contDiff.contDiffAt
  rw [he] at hd
  have hf : ContDiffAt ℝ n f x := reL.contDiff.contDiffAt.comp x hd
  rw [← iter_real h, he, ofRealL.iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem iteratedFDeriv_extend_ofReal
    (h : ContDiffAt ℂ n (extend f) (ofReal x)) :
    iteratedFDeriv ℂ n (extend f) (ofReal x) = mapMulti (iteratedFDeriv ℝ n f x) :=
  multi_ext fun v =>
    (iteratedFDeriv_extend_ofReal_apply h v).trans (mapMulti_ofReal _ v).symm

theorem norm_iteratedFDeriv_extend_ofReal
    (h : ContDiffAt ℂ n (extend f) (ofReal x)) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ‖iteratedFDeriv ℂ n (extend f) (ofReal x)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [← norm_ofReal, ← iteratedFDeriv_extend_ofReal_apply h]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [Function.comp_apply, norm_ofReal, le_refl]

variable {g : Cplx E → X}

theorem iteratedFDeriv_ofReal (h : ContDiffAt ℂ n g (z + ofReal x)) :
    iteratedFDeriv ℝ n (fun y => g (z + ofReal y)) x =
      (liftMulti (n := n) (E := E) (X := X)).symm (iteratedFDeriv ℂ n g (z + ofReal x)) := by
  have h' : ContDiffAt ℂ n (fun w => g (z + w)) (ofReal x) :=
    h.comp _ (contDiffAt_const.add contDiffAt_id)
  refine ContinuousMultilinearMap.ext fun v => (iter_real h' v).trans ?_
  rw [iteratedFDeriv_comp_add_left, liftMulti_symm_apply]

theorem norm_iteratedFDeriv_ofReal (h : ContDiffAt ℂ n g (z + ofReal x)) :
    ‖iteratedFDeriv ℝ n g (z + ofReal x)‖ ≤
      2 ^ n * ‖iteratedFDeriv ℝ n (fun y => g (z + ofReal y)) x‖ := by
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars,
    iteratedFDeriv_ofReal h]
  have hn := norm_liftMulti_le
    ((liftMulti (E := E) (X := X) (n := n)).symm (iteratedFDeriv ℂ n g (z + ofReal x)))
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hn

theorem cbound_ofReal {M : ℝ} (h : ContDiffAt ℂ n g z)
    (hc : CBound n (fun y => g (z + ofReal y)) 0 M) :
    CBound n g z (2 ^ n * M) := by
  refine ⟨h.restrict_scalars ℝ, fun j hj => ?_⟩
  have he : z + ofReal 0 = z := by rw [ofReal_zero, add_zero]
  conv_lhs => rw [← he]
  have hd : ContDiffAt ℂ j g (z + ofReal 0) := by
    rw [he]
    exact h.of_le (by exact_mod_cast hj)
  exact (norm_iteratedFDeriv_ofReal hd).trans
    (mul_le_mul (pow_le_pow_right₀ one_le_two hj) (hc.bound j hj)
      (norm_nonneg _) (pow_nonneg zero_le_two _))

end Cplx

end

end

end OAI.MathematicalPhysics.NewtonianGravity
