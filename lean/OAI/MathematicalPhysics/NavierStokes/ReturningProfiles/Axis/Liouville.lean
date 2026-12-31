module

public import OAI.Analysis.VectorCalculus.PlanarTurns
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.Analysis.MaximumPrinciple.Scalar

/-!
# Axisymmetric Liouville theorem in similarity variables

A whole-time solution of the zoom equations with bounded velocity and
derivatives that is axisymmetric is trivial (in the decaying class).
Used in Lemma 7.4.

Both axial swirl and vorticity divided by radius are eliminated
by maximum principles. We give a Cartesian proof; in particular
we don't need scalar regularity theory at the axis.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.MaximumPrinciple OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

open Filter Set Function Real
open scoped Topology ContDiff

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Axis

open Analysis.VectorCalculus.ISynth
open scoped Analysis.VectorCalculus.FastVector

/-! ## Axisymmetric Liouville -/

@[expose] public section

/-- Drift (our convention: `∂ₜ - Δ + adv drift`). -/
def drift (u : R3 → R3) (x : R3) : R3 := x + u x

/-- Classical solution, with a few derivatives bounded globally.
For convenience we include both velocity and vorticity equations. -/
structure Solution (u : ℝ → R3 → R3) (C : ℝ) : Prop where
  pos : 0 < C
  speed (t x) : ‖u t x‖ ≤ C
  lip (t x) : ‖fderiv ℝ (u t) x‖ ≤ C
  lip_curl (t x) : ‖fderiv ℝ (curl (u t)) x‖ ≤ C
  smooth : ContDiff ℝ ∞ (uncurry u)
  free (t) : coordDivergence (u t) = 0
  pde (t) : ∃ p, Differentiable ℝ p ∧ ∀ x, HasDerivAt (u · x)
    (coordLaplacian (u t) x - advect (drift (u t)) (u t) x - u t x - grad p x) t
  vorticity (t x) : HasDerivAt (fun s => curl (u s) x)
    (coordLaplacian (curl (u t)) x - advect (drift (u t)) (curl (u t)) x -
      (2 : ℝ) • curl (u t) x + advect (curl (u t)) (u t) x) t

structure Symmetric (u : ℝ → R3 → R3) (a : R3) : Prop where
  unit : ‖a‖ = 1
  invariant (t θ x) : u t (turn a θ x) = turn a θ (u t x)

end

variable {u : ℝ → R3 → R3} {a : R3} {C : ℝ}

lemma Symmetric.neg (s : Symmetric u a) : Symmetric u (-a) := by
  refine ⟨by rw [norm_neg, s.unit], fun t θ x => ?_⟩
  have : turn (-a) θ = turn a (-θ) := by funext; simp [turn]
  rw [this, s.invariant]

namespace Solution

variable (h : Solution u C)

section
include h

lemma confine (t : ℝ) (x : R3) :
    ‖x‖ ^ 2 - C ^ 2 ≤ 2 * dot x (drift (u t) x) :=
  Confine.inward (by simpa [drift] using h.speed t x)

lemma smooth_curl : ContDiff ℝ ∞ (uncurry (fun t => curl (u t))) :=
  contDiff_iff_contDiffAt.mpr fun _ => curl_op.uncurry h.smooth.contDiffAt (by decide)

lemma space (t : ℝ) : ContDiff ℝ 2 (u t) :=
  (h.smooth.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)

lemma space_curl (t : ℝ) : ContDiff ℝ 2 (curl (u t)) :=
  (h.smooth_curl.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)

lemma diff (t : ℝ) : Differentiable ℝ (u t) :=
  (h.space t).differentiable (by decide)

lemma diff_curl (t : ℝ) : Differentiable ℝ (curl (u t)) :=
  (h.space_curl t).differentiable (by decide)

lemma negative_lap (t : ℝ) (x : R3) : curl (curl (u t)) x = - coordLaplacian (u t) x := by
  rw [curl_curl (h.space t).contDiffAt, h.free, grad_op.zero, Pi.zero_apply, zero_sub]

end

/-! ### Axial rotation field `cross a` -/

lemma cross_diff (a : R3) : Differentiable ℝ (cross a) := (crossCLM ℝ a).differentiable

lemma adv_cross (a : R3) (v : R3 → R3) (x : R3) :
    advect v (cross a) x = cross a (v x) := by
  change advect v (crossCLM ℝ a) x = _
  rw [advect_eq_fderiv, (crossCLM ℝ a).fderiv]
  rfl

lemma curl_X (a x : R3) : curl (cross a) x = (2 : ℝ) • a := by
  simpa using curl_position a x

lemma div_X (a x : R3) : coordDivergence (cross a) x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← dot_unitVec_left, ← advect_unitVec (𝕜 := ℝ), adv_cross, dot_cross_self_right]

lemma lap_X (a x : R3) : coordLaplacian (cross a) x = 0 := by
  change coordLaplacian (crossCLM ℝ a) x = 0
  unfold coordLaplacian partialDeriv
  simp

variable (s : Symmetric u a)

include s in
lemma size_X (x : R3) : ‖cross a x‖ ≤ ‖x‖ := by simpa [s.unit] using norm_cross_le a x

include h s in
lemma bracket (t : ℝ) (x : R3) : advect (cross a) (u t) x = cross a (u t x) := by
  have d := ((h.diff t _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_turn s.unit 0 x))
  simp only [comp_def, s.invariant, turn_angle_zero] at d
  rw [advect_eq_fderiv]
  simpa using d.unique (hasDerivAt_turn s.unit 0 (u t x))

/-! ### Swirl vanishes -/

def swirl (a : R3) (v : R3 → R3) (x : R3) : ℝ := dot (cross a x) (v x)

include h in
lemma space_swirl (a : R3) (t : ℝ) : ContDiff ℝ 2 (swirl a (u t)) :=
  contDiff_dot (contDiff_cross contDiff_const contDiff_id) (h.space t)

include h s in
lemma grad_swirl (t : ℝ) :
    grad (swirl a (u t)) = fun x => cross (cross a x) (curl (u t) x) := by
  funext x
  have e := advect_symm (cross_diff a x) (h.diff t x)
  rw [h.bracket s, adv_cross, cross_skew (curl _ _), curl_X, cross_smul_left,
    two_smul ℝ] at e
  unfold swirl
  linear_combination (norm := abel) -e

include h s in
lemma lap_swirl (t : ℝ) (x : R3) :
    coordLaplacian (swirl a (u t)) x =
      2 * dot a (curl (u t) x) + dot (cross a x) (coordLaplacian (u t) x) := by
  rw [← coordDivergence_grad (h.space_swirl a t).contDiffAt, h.grad_swirl s,
    coordDivergence_cross (cross_diff a x) (h.diff_curl t x), curl_X, dot_smul_right, dot_comm _ a,
    h.negative_lap, dot_neg_right, sub_neg_eq_add]

include h in
lemma adv_swirl (a : R3) (t : ℝ) (x : R3) :
    dot (drift (u t) x) (grad (swirl a (u t)) x) =
      swirl a (u t) x + dot (cross a x) (advect (drift (u t)) (u t) x) := by
  rw [← advect_eq_dot]
  have e := advect_bil (drift (u t)) (dotCLM ℝ) (cross_diff a x) (h.diff t x)
  rw [adv_cross, dotCLM_apply, drift, cross_add_right, dot_add_left,
    dot_comm (cross a (u t x)), dot_cross_self_right, add_zero] at e
  exact e

lemma turn_rate (ha : ‖a‖ = 1) {p : R3 → ℝ} (hp : Differentiable ℝ p) (x : R3) (θ : ℝ) :
    HasDerivAt (fun θ => p (turn a θ x)) (dot (cross a (turn a θ x)) (grad p (turn a θ x))) θ := by
  rw [dot_comm, dot_grad_real]
  exact (hp _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_turn ha θ x)

-- Pick a point on the rotation orbit where the angular pressure derivative vanishes.
include h s in
lemma pressure_turn (t : ℝ) (x : R3) {p : R3 → ℝ} (hp : Differentiable ℝ p) :
    ∃ y, swirl a (u t) y = swirl a (u t) x ∧ ‖y‖ = ‖x‖ ∧ dot (cross a y) (grad p y) = 0 := by
  have d := turn_rate s.unit hp x
  obtain ⟨θ, -, zero⟩ := exists_hasDerivAt_eq_zero two_pi_pos
    (fun θ _ => (d θ).continuousAt.continuousWithinAt) (by simp [turn]) (fun θ _ => d θ)
  refine ⟨turn a θ x, ?_, norm_turn s.unit .., zero⟩
  have e := turn_rate s.unit ((h.space_swirl a t).differentiable (by decide)) x
  simp_rw [h.grad_swirl s, dot_cross_self_left] at e
  simpa using is_const_of_deriv_eq_zero (fun θ => (e θ).differentiableAt)
    (fun θ => (e θ).deriv) θ 0

-- Extra (singular) radial drift for the swirl equation.
include h s in
lemma radial (t : ℝ) (x : R3) (hx : 0 < swirl a (u t) x) :
    ∃ b, 0 ≤ dot x b ∧ dot b (grad (swirl a (u t)) x) = 2 * dot a (curl (u t) x) := by
  have hn : cross a x ≠ 0 := by
    intro e
    rw [swirl, e, dot_zero_left] at hx
    exact lt_irrefl _ hx
  refine ⟨(2 / ‖cross a x‖ ^ 2) • cross (cross a x) a, ?_, ?_⟩
  · rw [dot_smul_right, dot_cross, dot_self]
    positivity
  · rw [dot_smul_left, h.grad_swirl s, dot_cross_cross, dot_cross_self_left, mul_zero,
      sub_zero, dot_self, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

include h s in
lemma swirl_nonpos (t : ℝ) (x : R3) : swirl a (u t) x ≤ 0 := by
  refine Confine.maximum (C := C) zero_lt_one (C ^ 2) isClosed_univ
    ?_ (h.space_swirl a) ?_ ?_ t x (mem_univ _)
  · exact (contDiff_dot (contDiff_cross contDiff_const contDiff_snd) h.smooth).continuous
  · intro t x _
    refine (le_abs_self _).trans ((norm_dot_le (cross a x) (u t x)).trans ?_)
    rw [mul_comm]
    exact mul_le_mul (h.speed t x) (size_X s x) (norm_nonneg _) h.pos.le
  intro t x _ hx
  obtain ⟨p, hp, d⟩ := h.pde t
  obtain ⟨y, e, n, pressure⟩ := h.pressure_turn s t x hp
  obtain ⟨b, hb, eq⟩ := h.radial s t y (hx.trans_eq e.symm)
  refine ⟨y, drift (u t) y + b, _, e, n, univ_mem, ?_,
    (dotCLM ℝ (cross a y)).hasFDerivAt.comp_hasDerivAt t (d y), ?_⟩
  · rw [dot_add_right]
    linarith only [hb, h.confine t y]
  · rw [Confine.L, one_mul, dot_comm, dot_add_left, h.adv_swirl, eq, h.lap_swirl s,
      dotCLM_apply, swirl]
    simp only [dot_sub_right, pressure]
    exact le_of_eq (by ring)

include h s in
lemma swirl_zero (t : ℝ) : swirl a (u t) = 0 :=
  funext fun x => le_antisymm (h.swirl_nonpos s t x) (by
    simpa [swirl] using h.swirl_nonpos s.neg t x)

/-! ### Vorticity aligned with the rotation field -/

/-- Coefficient along v (zero at v = 0). -/
def along (v w : R3) := dot v w / ‖v‖ ^ 2

lemma parallel {v w : R3} (hv : v ≠ 0) (e : cross v w = 0) :
    w = along v w • v := by
  have g := cross_cross_right v v w
  rw [e, cross_zero_right, dot_self] at g
  rw [along, div_eq_inv_mul, mul_smul, sub_eq_zero.mp g.symm,
    inv_smul_smul₀ (by positivity)]

lemma along_spec (hp : 0 < C) {v w : R3} (e : cross v w = 0)
    (b : ‖w‖ ≤ C * ‖v‖) : w = along v w • v ∧ along v w ≤ C := by
  by_cases hv : v = 0
  · subst v
    simp at b
    simp [b, along, hp.le]
  have hw := parallel hv e
  rw [hw, norm_smul] at b
  exact ⟨hw, (le_abs_self _).trans (le_of_mul_le_mul_right b (norm_pos_iff.mpr hv))⟩

include h s

lemma cross_zero (t : ℝ) : (fun x => cross (cross a x) (curl (u t) x)) = 0 := by
  rw [← h.grad_swirl s, h.swirl_zero s, grad_op.zero]

lemma bracket_curl (t : ℝ) (x : R3) :
    cross a (curl (u t) x) = advect (cross a) (curl (u t)) x := by
  have e := curl_cross (cross_diff a x) (h.diff_curl t x)
  rw [h.cross_zero s, curl_op.zero, adv_cross, div_X,
    coordDivergence_curl (h.space t).contDiffAt, zero_smul, zero_smul, add_zero, sub_zero] at e
  exact sub_eq_zero.mp e.symm

lemma orthogonal (t : ℝ) (x : R3) : dot a (curl (u t) x) = 0 := by
  by_cases hx : cross a x = 0
  · have e := h.lap_swirl s t x
    rw [h.swirl_zero s, coordLaplacian_zero, Pi.zero_apply, hx, dot_zero_left] at e
    linarith only [e]
  · rw [parallel hx (congrFun (h.cross_zero s t) x),
      dot_smul_right, dot_cross_self_left, mul_zero]

def eta (v : R3 → R3) (a x : R3) := along (cross a x) (curl v x)

lemma eta_spec (t : ℝ) (x : R3) :
    curl (u t) x = eta (u t) a x • cross a x ∧ eta (u t) a x ≤ C := by
  refine along_spec h.pos (congrFun (h.cross_zero s t) x) ?_
  have e : ‖curl (u t) x‖ ≤ ‖cross a (curl (u t) x)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [norm_cross_sq, s.unit, ← dot_eq_inner, h.orthogonal s]
  rw [h.bracket_curl s, advect_eq_fderiv] at e
  exact e.trans ((ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right (h.lip_curl t x) (norm_nonneg _)))

lemma stretch (t : ℝ) (x : R3) : ∃ c ≤ C, cross a (u t x) = c • cross a x := by
  have e : cross (cross a x) (cross a (u t x)) = 0 := by
    have q : dot (cross a x) (u t x) = 0 := congrFun (h.swirl_zero s t) x
    rw [cross_cross_right, q, dot_comm, dot_cross_self_left, zero_smul, zero_smul, sub_self]
  obtain ⟨eq, b⟩ := along_spec h.pos e (by
    rw [← h.bracket s, advect_eq_fderiv]
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right (h.lip t x) (norm_nonneg _)))
  exact ⟨_, b, eq⟩

/-! ### Vorticity also vanishes

Compare to multiples of X on half-spaces given by the sign of e · X.
Testing just one component of the equation avoids any issues of smooth
extension or diffusion at the axis for η.
-/

variable {M α : ℝ}

/-- If `η ≤ M`, then also `η ≤ α` for `C (M - α) ≤ 3α` and nonnegative `α`.
Compare on a half-space. The operator applied to `curl u - α X` yields
`((c - 2)(η - α) - 3α) X`, with sign favorable for the comparison when
`η > α`, by the bound on stretching `c`. -/
lemma compare (e : R3) (hm : ∀ t x, eta (u t) a x ≤ M)
    (ha : 0 ≤ α) (ha' : C * (M - α) ≤ 3 * α) :
    ∀ t x, 0 ≤ dot e (cross a x) →
      (eta (u t) a x - α) * dot e (cross a x) ≤ 0 := by
  let g (x : R3) := dot e (cross a x)
  have hg : Continuous g := (dotCLM ℝ e).continuous.comp (crossCLM ℝ a).continuous
  let v (t : ℝ) (x : R3) := curl (u t) x - α • cross a x
  let f (t : ℝ) (x : R3) := dotCLM ℝ e (v t x)
  have hd : ContDiff ℝ 2 (fun x => α • cross a x) :=
    (crossCLM ℝ a).contDiff.const_smul α
  have hv (t : ℝ) : ContDiff ℝ 2 (v t) := (h.space_curl t).sub hd
  have fe (t x) : f t x = (eta (u t) a x - α) * dot e (cross a x) := by
    unfold f v
    rw [dotCLM_apply, (h.eta_spec s t x).1, ← sub_smul, dot_smul_right]
  simp_rw [← fe]
  have hp := h.pos
  refine Confine.maximum (C := C * ‖e‖) zero_lt_one (C ^ 2) (isClosed_le continuous_const hg)
    ?_ (fun t => (dotCLM ℝ e).contDiff.comp (hv t)) ?_ ?_
  · exact (dotCLM ℝ e).continuous.comp
      (h.smooth_curl.continuous.sub (hd.continuous.comp continuous_snd))
  · intro t x hx
    have ge : eta (u t) a x - α ≤ C :=
      (sub_le_self _ ha).trans (h.eta_spec s t x).2
    calc
      _ = (eta (u t) a x - α) * dot e (cross a x) := fe ..
      _ ≤ C * (‖e‖ * ‖x‖) := mul_le_mul ge
        ((le_abs_self _).trans ((norm_dot_le e _).trans
          (mul_le_mul_of_nonneg_left (size_X s x) (norm_nonneg _)))) hx hp.le
      _ = _ := (mul_assoc ..).symm
  -- Differential test in the interior.
  intro t x hx high
  change 0 ≤ dot e (cross a x) at hx
  rw [fe] at high
  have pos := pos_of_mul_pos_left high hx
  have gx : 0 < g x := pos_of_mul_pos_right high pos.le
  refine ⟨x, drift (u t) x, _, rfl, rfl, hg.continuousAt (Ici_mem_nhds gx),
    h.confine t x,
    (dotCLM ℝ e).hasFDerivAt.comp_hasDerivAt t
      ((h.vorticity t x).sub_const (α • cross a x)), ?_⟩
  obtain ⟨c, hc, eq⟩ := h.stretch s t x
  have stretch_term : advect (curl (u t)) (u t) x =
      eta (u t) a x • c • cross a x := by
    rw [advect_eq_fderiv, (h.eta_spec s t x).1, map_smul,
      ← advect_eq_fderiv, h.bracket s, eq]
  have coeff : (c - 2) * (eta (u t) a x - α) - 3 * α ≤ 0 :=
    sub_nonpos.mpr ((mul_le_mul (by linarith only [hc] : c - 2 ≤ C)
      (sub_le_sub_right (hm t x) _) pos.le hp.le).trans ha')
  unfold f
  rw [Confine.L, one_mul, dot_comm, ← advect_eq_dot, advect_clm _ _ ((hv t).differentiable (by decide) x),
    coordLaplacian_clm _ (hv t).contDiffAt]
  unfold v
  rw [coordLaplacian_sub (h.space_curl t).contDiffAt hd.contDiffAt, coordLaplacian_const_smul, lap_X,
    smul_zero, sub_zero,
    advect_sub_right _ (h.diff_curl t x) (hd.differentiable (by decide) x),
    advect_const_smul_right, adv_cross, drift, cross_add_right, stretch_term,
    eq, (h.eta_spec s t x).1]
  simp only [dotCLM_apply, dot_add_right, dot_sub_right, dot_smul_right]
  linear_combination mul_nonpos_of_nonpos_of_nonneg coeff hx

lemma eta_nonpos (t : ℝ) (x : R3) : eta (u t) a x ≤ 0 := by
  let f : ℝ × R3 → ℝ := fun z => eta (u z.1) a z.2
  let M := ⨆ z, f z
  have hm (t x) : eta (u t) a x ≤ M := le_ciSup (f := f)
    ⟨C, forall_mem_range.mpr fun _ => (h.eta_spec s ..).2⟩ (t, x)
  refine (hm t x).trans ?_
  by_contra! pos
  have hp := h.pos
  let α := C * M / (C + 3)
  have ha : 0 ≤ α := by unfold α; positivity
  have ha' : C * (M - α) ≤ 3 * α := by
    have eq : α * (C + 3) = C * M := div_mul_cancel₀ _ (by positivity)
    linarith only [eq]
  have small : α < M := (div_lt_iff₀ (by positivity)).mpr (by linarith only [pos])
  refine small.not_ge (ciSup_le ?_)
  rintro ⟨t, x⟩
  change eta (u t) a x ≤ α
  by_cases hx : cross a x = 0
  · simpa [eta, along, hx] using ha
  · have d : 0 < dot (cross a x) (cross a x) := by rw [dot_self]; positivity
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (h.compare s _ hm ha ha' t x d.le) d)

lemma curl_zero (t : ℝ) : curl (u t) = 0 := by
  funext x
  have lo : 0 ≤ eta (u t) a x := by
    simpa [eta, along, neg_div] using h.eta_nonpos s.neg t x
  rw [(h.eta_spec s t x).1, (h.eta_nonpos s t x).antisymm lo, zero_smul, Pi.zero_apply]

public lemma lap_zero (t : ℝ) (x : R3) : coordLaplacian (u t) x = 0 := by
  rw [← neg_eq_zero, ← h.negative_lap, h.curl_zero s, curl_op.zero, Pi.zero_apply]

/-- In particular every decaying slice vanishes. -/
public lemma liouville [HarmTheory] (t : ℝ) (decay : Tendsto (u t) (cocompact _) (𝓝 0))
    (x : R3) : u t x = 0 := by
  have harm : IsHarmonicOn (u t) univ := fun _ _ =>
    ⟨(h.space t).contDiffAt, Eventually.of_forall (h.lap_zero s t)⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (harm.liouville (h.speed t) x)) decay

end Solution

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Axis
