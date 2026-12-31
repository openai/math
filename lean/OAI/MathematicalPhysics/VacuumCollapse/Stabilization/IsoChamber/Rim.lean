module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Uniform bounds on the rim

Measure vector sizes using the metric and unit conormal, to obtain
an isometry invariant energy. On the spacelike rim this energy
uniformly controls the Euclidean norm, up to the physical
scale depending exponentially on time.

We deduce uniform time comparability under isometries: integrate
back to the small end along time lines. This also bounds the size
of the derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Coord _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "M" => V 4
local notation "Met" => M → Mat 4 4

variable {m : ℕ} {P r : ℝ} {g h : Met} {f l : M → M} {x v : M}

open Real (exp)

/-! ## Conormals and naturality -/

private def p (x : M) : M := tx 0 (sp x)

private lemma p_dot (x v : M) : p x ⬝ᵥ v = sp x ⬝ᵥ sp v := by
  unfold p dotProduct
  rw [Fin.sum_univ_succ]
  simp
  rfl

private def R (x : M) := rad (sp x) ^ 2

private lemma strict_R (x : M) : HasStrictFDerivAt R (fderiv ℝ R x) x :=
  ((contDiff_sq_rad (k := 1)).comp contDiff_sp).contDiffAt.hasStrictFDerivAt one_ne_zero

private lemma dR (x v : M) : fderiv ℝ R x v = 2 * (sp x ⬝ᵥ sp v) := by
  have e := ((contDiff_sq_rad (k := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
    (spCLM 3).hasFDerivAt
  exact (DFunLike.congr_fun e.fderiv v).trans (fderiv_sq_rad _ _)

/-- A function constant on the rim has radially proportional derivative. -/
lemma conormal_rim (hr : 0 < r) (hx : x ∈ rim r) {F : M → ℝ} {L : M →L[ℝ] ℝ}
    (hL : HasStrictFDerivAt F L x) (hF : ∀ y ∈ rim r, F y = F x) :
    ∃ c : ℝ, ∀ v, L v = c * (2 * (sp x ⬝ᵥ sp v)) := by
  change rad (sp x) = r at hx
  have ext : IsLocalExtrOn F {y | R y = R x} x := Or.inl <|
    eventually_mem_nhdsWithin.mono fun y hy =>
      (hF y (((sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp hy).trans hx)).ge
  obtain ⟨a, b, ne, e⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d (strict_R x) hL
  have eq (v) : b * L v = -a * (2 * (sp x ⬝ᵥ sp v)) := by
    rw [← dR, neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    exact DFunLike.congr_fun e v
  have nz : b ≠ 0 := by
    rintro rfl
    have v := (eq x).symm
    rw [← rad_sq, hx, zero_mul, mul_eq_zero_iff_right (by positivity), neg_eq_zero] at v
    exact ne (Prod.ext v rfl)
  exact ⟨-a/b, fun v => by rw [div_mul_eq_mul_div, eq_div_iff_mul_eq nz, mul_comm, eq]⟩

private lemma conormal (hr : 0 < r) (hf : Preserves r g h f) (hx : x ∈ rim r) :
    ∃ c : ℝ, (jacmat f x)ᵀ *ᵥ p (f x) = c • p x := by
  obtain ⟨c, eq⟩ := conormal_rim hr hx ((strict_R _).comp x
    ((hf.regular _ (rim_sub hx)).hasStrictFDerivAt (by decide)))
    (fun y hy => congrArg (· ^ 2) ((hf.edge hy).trans (hf.edge hx).symm))
  have e (v : M) : ((jacmat f x)ᵀ *ᵥ p (f x)) ⬝ᵥ v = (c • p x) ⬝ᵥ v := by
    apply mul_left_cancel₀ (two_ne_zero' ℝ)
    rw [transpose_mulVec_dot, p_dot, jacmat_mulVec, ← dR, smul_dotProduct, p_dot,
      smul_eq_mul, mul_left_comm]
    exact eq v
  exact ⟨c, funext fun i => by simpa using e (Pi.single i 1)⟩

/-! ## Size invariant for tangent vectors based at the rim

Here we work with spacetime vectors, including those transverse
to the rim. Use the metric and the normalized conormal. -/

private def denom (g : Met) (x : M) : ℝ := |bil (g x)⁻¹ (p x) (p x)|

private def size (g : Met) (x v : M) : ℝ :=
  √(|bil (g x) v v| + (p x ⬝ᵥ v)^2 / denom g x)

private lemma denom_pos (hr : 0 < r) (hg : Geometry m P r g) (hx : x ∈ rim r) :
    0 < denom g x := by
  refine abs_pos.mpr fun e => ?_
  have pn : p x ≠ 0 := fun h => hr.ne' ((show rad (sp x) = r from hx).symm.trans (by
    have H : sp x = 0 := by rw [← sp_tx 0 (sp x), ← p, h, sp_zero]
    rw [H, rad_zero]))
  let v := (g x)⁻¹ *ᵥ p x
  have ne := (hg.metric x).det_ne
  have vn : v ≠ 0 :=
    mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (mat_inv_det_ne ne)) pn
  have tan : sp x ⬝ᵥ sp v = 0 := by rw [← p_dot]; exact e
  exact (hg.spacelike _ hx v tan vn).ne' ((bil_raise_right ne v (p x)).trans e)

private lemma size_invariant (hr : 0 < r)
    (hg : Geometry m P r g) (hh : Geometry m P r h)
    (hf : Preserves r g h f) (hx : x ∈ rim r) (v : M) :
    size h (f x) (fderiv ℝ f x v) = size g x v := by
  obtain ⟨c, eq⟩ := conormal hr hf hx
  have dot : p (f x) ⬝ᵥ fderiv ℝ f x v = c * (p x ⬝ᵥ v) := by
    rw [← jacmat_mulVec, ← transpose_mulVec_dot, eq, smul_dotProduct, smul_eq_mul]
  have pull := hf.pulls (rim_sub hx)
  have den : denom h (f x) = c^2 * denom g x := by
    unfold denom
    rw [← bil_inv_pull _ (jac_ne pull (hg.metric x).det_ne), ← pull, eq,
      bil_smul_smul, abs_mul, abs_of_nonneg (sq_nonneg c)]
    rfl
  have ne : c^2 ≠ 0 :=
    left_ne_zero_of_mul (den ▸ (denom_pos hr hh (hf.edge hx)).ne')
  rw [size, dot, mul_pow, den, mul_div_mul_left _ _ ne, hf.invariant (rim_sub hx)]
  rfl

private lemma size_echo (hg : Geometry m P r g) (x v : M) :
    size g (x + tx P 0) v = exp P * size g x v := by
  have e : p (x + tx P 0) = p x := by rw [p, sp_add, sp_tx, add_zero]; rfl
  have pos := Real.exp_pos (2 * P)
  let := invertibleOfNonzero pos.ne'
  rw [size, size, denom, denom, hg.echo, e, smul_bil,
    Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (hg.metric x).det_ne),
    invOf_eq_inv, smul_bil, abs_mul, abs_mul, abs_inv, abs_of_pos pos,
    div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm _ (exp _), ← mul_add,
    Real.sqrt_mul pos.le, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

private lemma size_smul (g : Met) (x v : M) {c : ℝ} (hc : 0 ≤ c) :
    size g x (c • v) = c * size g x v := by
  rw [size, size, bil_smul_smul, abs_mul, abs_of_nonneg (sq_nonneg _),
    dotProduct_smul, smul_eq_mul, mul_pow, mul_div_assoc, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private lemma size_pos (hr : 0 < r) (hg : Geometry m P r g)
    (hx : x ∈ rim r) (hv : v ≠ 0) : 0 < size g x v := by
  refine Real.sqrt_pos.mpr ?_
  rw [p_dot]
  have pos := denom_pos hr hg hx
  by_cases tan : sp x ⬝ᵥ sp v = 0
  · rw [tan, zero_pow (by decide), zero_div, add_zero]
    exact abs_pos.mpr (hg.spacelike _ hx _ tan hv).ne'
  · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos (sq_pos_of_ne_zero tan) pos)

private lemma continuous_size (hr : 0 < r) (hg : Geometry m P r g)
    {z : M × M} (hz : z.1 ∈ rim r) :
    ContinuousAt (fun a : M × M => size g a.1 a.2) z := by
  have cp : ContinuousAt (fun a : M × M => p a.1) z :=
    (continuous_const.tx continuous_fst.sp).continuousAt
  have cg := (hg.metric z.1).contDiffAt.continuousAt.comp_of_eq
    (continuous_fst.continuousAt (x := z)) rfl
  have ci : ContinuousAt Inv.inv (g z.1) := continuousAt_matrix_inv _ (by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hg.metric z.1).det_ne)
  have cd : ContinuousAt (fun a : M × M => denom g a.1) z :=
    ((ci.comp_of_eq cg rfl).bil cp cp).abs
  exact ((cg.bil continuousAt_snd continuousAt_snd).abs.add
    ((((continuous_const.tx continuous_fst.sp).dotProduct continuous_snd).continuousAt.pow
      _).div cd (denom_pos hr hg hz).ne')).sqrt

/-! ## Uniform comparison and first derivative bound -/

@[expose] def band (r a b : ℝ) : Set M := {x | x ∈ rim r ∧ x 0 ∈ Icc a b}

lemma band_compact (r a b : ℝ) : IsCompact (band r a b) := by
  have e : band r a b = (fun y : ℝ × V 3 => tx y.1 y.2) '' (Icc a b ×ˢ {x | rad x = r}) := by
    refine Subset.antisymm (fun x hx => ⟨(x 0, sp x), ⟨hx.2, hx.1⟩, tx_sp _⟩) ?_
    rintro _ ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩
    show rad (sp (tx t x)) = r ∧ tx t x 0 ∈ _
    rw [sp_tx]
    exact ⟨hx, ht⟩
  rw [e]
  exact (isCompact_Icc.prod (isCompact_rad_eq r)).image (continuous_fst.tx continuous_snd)

private lemma size_bounds (hr : 0 < r) (hP : 0 < P) (hg : Geometry m P r g) :
    ∃ c > 0, ∃ C > 0, ∀ x ∈ rim r, ∀ v,
      size g x v ∈ Icc (c * (exp (x 0) * ‖v‖)) (C * (exp (x 0) * ‖v‖)) := by
  let ratio (z : M × M) := size g z.1 z.2 / exp (z.1 0)
  have cp := (band_compact r 0 (0 + P)).prod (isCompact_sphere (0 : M) 1)
  have cr : ContinuousOn ratio (band r 0 (0 + P) ×ˢ Metric.sphere 0 1) :=
    fun _ hz => ((continuous_size hr hg hz.1.1).div
      (((continuous_apply _).comp continuous_fst).rexp.continuousAt)
      (Real.exp_ne_zero _)).continuousWithinAt
  obtain ⟨c, hc, lo⟩ := cp.exists_forall_le' cr fun _ hz =>
    div_pos (size_pos hr hg hz.1.1 (Metric.ne_of_mem_sphere hz.2 one_ne_zero)) (Real.exp_pos _)
  obtain ⟨B, hi⟩ := cp.bddAbove_image cr
  refine ⟨c, hc, max B c, hc.trans_le (le_max_right ..), fun x hx v => ?_⟩
  by_cases vn : v = 0
  · have e := size_smul g x v (le_refl 0)
    rw [zero_smul, zero_mul] at e
    simp [vn, e]
  let w := ‖v‖⁻¹ • v
  have pos := norm_pos_iff.mpr vn
  have unit : w ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne']
  have per : Function.Periodic (fun t => ratio (tx t (sp x), w)) P := by
    intro t
    dsimp only [ratio]
    rw [tx_zero, tx_zero, Real.exp_add, mul_comm (exp t)]
    rw [show tx (t + P) (sp x) = tx t (sp x) + tx P 0 by rw [← tx_add, add_zero]]
    rw [size_echo hg, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  obtain ⟨t, ht, eq⟩ := (per.image_Icc hP 0).symm.subset (mem_range_self (x 0))
  rw [tx_sp] at eq
  have mem : tx t (sp x) ∈ band r 0 (0 + P) :=
    ⟨show rad (sp (tx t (sp x))) = r by rw [sp_tx]; exact hx, ht⟩
  have hz := mk_mem_prod mem unit
  dsimp only [ratio, w] at eq
  rw [size_smul _ x _ (inv_nonneg.mpr pos.le), ← div_eq_inv_mul, ← div_mul_eq_div_div_swap] at eq
  have good := mul_pos (Real.exp_pos (x 0)) pos
  exact ⟨(le_div_iff₀ good).mp ((lo _ hz).trans_eq eq),
    (div_le_iff₀ good).mp (eq.symm.trans_le
      ((hi (mem_image_of_mem ratio hz)).trans (le_max_left ..)))⟩

private lemma weighted_D (hr : 0 < r) (hP : 0 < P)
    (hg : Geometry m P r g) (hh : Geometry m P r h) :
    ∃ C > 0, ∀ {f}, Preserves r g h f → ∀ x ∈ rim r, ∀ v,
      exp (f x 0) * ‖fderiv ℝ f x v‖ ≤ C * (exp (x 0) * ‖v‖) := by
  obtain ⟨_, _, C, hC, bg⟩ := size_bounds hr hP hg
  obtain ⟨d, hd, _, _, bh⟩ := size_bounds hr hP hh
  refine ⟨C/d, div_pos hC hd, fun {f} hf x hx v => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hd]
  exact (bh _ (hf.edge hx) _).1.trans
    ((size_invariant hr hg hh hf hx _).trans_le (bg x hx v).2)

/-! ## Time control -/

private lemma weighted_T (hr : 0 < r) (hP : 0 < P)
    (hg : Geometry m P r g) (hh : Geometry m P r h) :
    ∃ C > 0, ∀ {f l}, Pair r g h f l → ∀ x ∈ rim r,
      exp (f x 0) ≤ C * exp (x 0) := by
  obtain ⟨C, hC, b⟩ := weighted_D hr hP hg hh
  refine ⟨C, hC, fun {f l} q x hx => ?_⟩
  let z t := tx t (sp x)
  have mem (t) : z t ∈ rim r := by
    show rad (sp (tx t (sp x))) = r
    rw [sp_tx]
    exact hx
  let F t := exp (f (z t) 0)
  let e : M := Pi.single 0 1
  let F' t := F t * fderiv ℝ f (z t) e 0
  have d (t) : HasDerivAt F (F' t) t :=
    (hasDerivAt_pi.mp ((q.fwd.diff (rim_sub (mem t))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_tx_left' t (sp x))) 0).exp
  let G t := C * exp t
  have up (t) : |F' t| ≤ G t := by
    have bound := b q.fwd _ (mem t) e
    have unit : ‖e‖ = 1 := by rw [show e = tx 1 0 from (tx_single_zero 1).symm, norm_tx]; simp
    rw [unit, mul_one] at bound
    rw [abs_mul, abs_of_pos (show 0 < F t from Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ 0) (Real.exp_pos _).le).trans bound
  have dg (t) : HasDerivAt G (G t) t := (Real.hasDerivAt_exp t).const_mul C
  have anti : Antitone (F - G) :=
    antitone_of_hasDerivAt_nonpos (fun t => (d t).sub (dg t))
      (fun t => sub_nonpos.mpr (abs_le.mp (up t)).2)
  have mono : Monotone (F + G) :=
    monotone_of_hasDerivAt_nonneg (fun t => (d t).add (dg t))
      (fun t => neg_le_iff_add_nonneg.mp (abs_le.mp (up t)).1)
  let s := x 0
  suffices F s - G s ≤ 0 by
    simpa only [F, G, z, s, tx_sp] using sub_nonpos.mp this
  by_contra! pos
  let lo := Real.log (F s - G s)
  let hi := Real.log (F s + G s)
  obtain ⟨R, low⟩ := (band_compact r lo hi).bddBelow_image (f := fun y => l y 0) fun _ hy =>
    ((continuous_apply _).continuousAt.comp
      (q.bwd.diff (rim_sub hy.1)).continuousAt).continuousWithinAt
  obtain ⟨t, ht⟩ := exists_lt (min s R)
  have ts := (lt_min_iff.mp ht).1.le
  have gn u : 0 < G u := mul_pos hC (Real.exp_pos u)
  apply (lt_min_iff.mp ht).2.not_ge
  refine low ⟨f (z t), ⟨q.fwd.edge (mem t), ?_, ?_⟩, congrFun (q.left (rim_sub (mem t))) 0⟩
  · exact (Real.log_le_iff_le_exp pos).mpr ((anti ts).trans (sub_le_self _ (gn t).le))
  · exact (Real.le_log_iff_exp_le (add_pos (Real.exp_pos _) (gn s))).mpr
      ((le_add_of_nonneg_right (gn t).le).trans (mono ts))

lemma rim_control (hr : 0 < r) (hP : 0 < P)
    (hg : Geometry m P r g) (hh : Geometry m P r h) :
    ∃ a b C : ℝ, ∀ {f l}, Pair r g h f l → ∀ x ∈ rim r,
      f x ∈ band r (x 0 - a) (b + x 0) ∧ ‖fderiv ℝ f x‖ ≤ C := by
  obtain ⟨a, ha, lo⟩ := weighted_T hr hP hh hg
  obtain ⟨b, hb, hi⟩ := weighted_T hr hP hg hh
  obtain ⟨C, hC, bound⟩ := weighted_D hr hP hg hh
  refine ⟨Real.log a, Real.log b, C * a, fun {f l} q x hx => ?_⟩
  have edge := q.fwd.edge hx
  have e := lo q.symm _ edge
  rw [q.left (rim_sub hx)] at e
  refine ⟨⟨edge, sub_le_iff_le_add'.mpr (Real.exp_le_exp.mp ?_), Real.exp_le_exp.mp ?_⟩, ?_⟩
  · rwa [Real.exp_add, Real.exp_log ha]
  · rw [Real.exp_add, Real.exp_log hb]
    exact hi q x hx
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_pos hC ha).le fun v =>
    le_of_mul_le_mul_left ?_ (Real.exp_pos (f x 0))
  calc
    _ ≤ C * (exp (x 0) * ‖v‖) := bound q.fwd x hx v
    _ ≤ C * ((a * exp (f x 0)) * ‖v‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right e (norm_nonneg _)) hC.le
    _ = _ := by ac_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber
