module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDisk
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMultiply
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDiffeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Along the isotopy

Geometry, pullback operators, infinitesimal generators.
For use in `Endpoint`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Motion

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix
open Function
open _root_.Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

/-!
## Geometry throughout delivery

Write φ for the path of diffeomorphisms `iso i j`, ψ for the inverse path.
In this file:
* slicing smooth functions of space and time;
* `jacIso` and `jacDet`;
* the transport generator `wind`: `∂t φ = wind · ∂x φ`
  (more directly `∂t ψ = - wind ∘ ψ`);
* the lift `carry`, as `jumpP` throughout the isotopy.
  Its reverse-path velocity is Hamiltonian (linear Hamiltonian).
These will enter the proof of `DeliveryAPI`.
-/

section

/-! ### Slicing -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def dt (f : ℝ → E → F) (t : ℝ) (x : E) : F :=
  fderiv ℝ (uncurry f) (t,x) (1,0)

variable {f : ℝ → E → F} {m n : ℕ∞ω}

lemma dt_cd (hf : ContDiff ℝ m (uncurry f)) (hn : n+1 ≤ m) :
    ContDiff ℝ n (uncurry (dt f)) :=
  (hf.fderiv_right hn).clm_apply contDiff_const

lemma spatial_cd (hf : ContDiff ℝ m (uncurry f)) (hn : n+1 ≤ m) (v : E) :
    ContDiff ℝ n (uncurry fun t x => fderiv ℝ (f t) x v) :=
  ContDiff.fderiv_apply (f := fun p : ℝ × E => f p.1)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd contDiff_const hn

lemma dt_has (hf : Differentiable ℝ (uncurry f)) (t x) :
    HasDerivAt (fun s => f s x) (dt f t x) t := by
  exact (hf (t,x)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const _ x))

lemma spatial_eq (hf : Differentiable ℝ (uncurry f)) (t x v) :
    fderiv ℝ (f t) x v = fderiv ℝ (uncurry f) (t,x) (0,v) :=
  congrArg (· v) ((hf (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv

lemma graph_has (hf : Differentiable ℝ (uncurry f))
    {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => f s (x s)) (dt f t (x t) + fderiv ℝ (f t) (x t) v) t := by
  rw [spatial_eq hf, dt, ← map_add, show ((1,0) : ℝ × E) + (0,v) = (1,v) by simp]
  exact (hf (t,x t)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x s)) t
    ((hasDerivAt_id t).prodMk hx)

lemma spatial_has (hf : ContDiff ℝ ∞ (uncurry f)) (t x v) :
    HasDerivAt (fun s => fderiv ℝ (f s) x v) (fderiv ℝ (dt f t) x v) t := by
  have hd := hf.differentiable (by simp)
  let g := fderiv ℝ (uncurry f)
  have hg : Differentiable ℝ g :=
    (hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiable (by simp)
  have hw (u w : ℝ × E) :
      fderiv ℝ (fun p => g p w) (t,x) u = fderiv ℝ g (t,x) u w := by
    rw [fderiv_clm_apply (hg _) (differentiableAt_const w)]
    simp
  rw [spatial_eq (f := dt f) (hg.clm_apply (differentiable_const _))]
  simp only [spatial_eq hd]
  convert dt_has (f := fun t x => g (t,x) (0,v))
    (hg.clm_apply (differentiable_const _)) t x using 1
  have hs : minSmoothness ℝ 2 ≤ ∞ := by simp
  exact (hw ..).trans ((hf.contDiffAt.isSymmSndFDerivAt hs _ _).trans (hw ..).symm)

end

/-! ### Jacobian -/

lemma slice_cd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {m : ℕ∞ω} (hf : ContDiff ℝ m (uncurry f)) (t) :
    ContDiff ℝ m (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

variable (i j : Disk Y)

def jacIso (t : ℝ) (x : V 3) : Mat 3 3 := jacmat (iso i j t) x

def jacDet (t : ℝ) (x : V 3) : ℝ := (jacIso i j t x).det

lemma iso_joint : ContDiff ℝ ∞ (uncurry (iso i j)) := iso_cd i j

lemma iso_diff : Differentiable ℝ (uncurry (iso i j)) :=
  (iso_joint i j).differentiable (by simp)

lemma iso_slice_diff (t) : Differentiable ℝ (iso i j t) :=
  (slice_cd (iso_joint i j) t).differentiable (by simp)

lemma iso_add (t x k) : iso i j t (x + grid k) = iso i j t x + grid k :=
  iso_grid ..

lemma iso_left (t x) : iso j i t (iso i j t x) = x :=
  iso_inv ..

lemma jacIso_mul (t x v) :
    jacIso i j t x *ᵥ v = fderiv ℝ (iso i j t) x v :=
  jacmat_mulVec ..

lemma jacIso_cd : ContDiff ℝ ∞ (uncurry (jacIso i j)) := by
  refine contDiff_matrix.mpr fun a c => ?_
  simp only [uncurry, jacIso, jacmat_apply]
  exact contDiff_pi.mp (spatial_cd (iso_joint i j) (by simp) _) a

lemma jacDet_cd : ContDiff ℝ ∞ (uncurry (jacDet i j)) :=
  (jacIso_cd i j).matrix_det

lemma jacIso_per (t) : TPer (jacIso i j t) := by
  intro x k
  ext a c
  simp only [jacIso, jacmat_apply, pd]
  rw [← fderiv_comp_add_right, show (fun y => iso i j t (y + grid k)) = _
    from funext (fun y => iso_add i j t y k), fderiv_add_const]

lemma jacDet_per (t) : TPer (jacDet i j t) :=
  fun x k => congrArg Matrix.det (jacIso_per i j t x k)

lemma jacIso_inv (t x) :
    jacIso j i t (iso i j t x) * jacIso i j t x = 1 := by
  rw [jacIso, jacIso, ← jacmat_comp (iso_slice_diff j i _ _) (iso_slice_diff i j _ _),
    show iso j i t ∘ iso i j t = id from funext (iso_left i j t), jacmat_id]

lemma jacIso_zero (x) : jacIso i j 0 x = 1 := by
  rw [jacIso, show iso i j 0 = id from funext (iso_zero i j), jacmat_id]

lemma jacDet_pos (t x) : 0 < jacDet i j t x := by
  by_contra! h
  obtain ⟨⟨s,y⟩, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ (t,x)) (mem_univ (0,x))
    (jacDet_cd i j).continuous.continuousOn (show (0:ℝ) ∈ _ from ⟨h, by
      simp [jacDet, jacIso_zero]⟩)
  change (jacIso i j s y).det = 0 at hy
  simpa [Matrix.det_mul, hy] using congrArg Matrix.det (jacIso_inv i j s y)

/-! ### Velocity -/

def wind (t : ℝ) (x : V 3) : V 3 :=
  -dt (iso j i) t (iso i j t x)

lemma wind_cd : ContDiff ℝ ∞ (uncurry (wind i j)) :=
  ((dt_cd (iso_joint j i) (by simp)).comp (contDiff_fst.prodMk (iso_joint i j))).neg

lemma wind_per (t) : TPer (wind i j t) := by
  intro x k
  rw [wind, iso_add]
  refine congrArg Neg.neg ?_
  refine (dt_has (iso_diff j i) _ _).unique ?_
  simp only [iso_add]
  exact (dt_has (iso_diff j i) _ _).add_const _

lemma dt_reverse (t x) : dt (iso j i) t x = -wind i j t (iso j i t x) := by
  rw [wind, iso_left, neg_neg]

lemma dt_forward (t x) : dt (iso i j) t x = fderiv ℝ (iso i j t) x (wind i j t x) := by
  have h := graph_has (iso_diff i j) (dt_has (iso_diff j i) t (iso i j t x))
  simp only [iso_left] at h
  rw [wind, map_neg]
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const _ _))

private lemma dt_jac_reverse (t x v) :
    HasDerivAt (fun s => jacIso j i s x *ᵥ v)
      (-(jacmat (wind i j t) (iso j i t x) *ᵥ (jacIso j i t x *ᵥ v))) t := by
  have h := spatial_has (iso_joint j i) t x v
  have hw := (slice_cd (wind_cd i j) t).differentiable (by simp)
  rw [show dt (iso j i) t = -(wind i j t ∘ iso j i t) from funext (dt_reverse i j t),
    fderiv_neg, fderiv_comp x (hw _) (iso_slice_diff j i t x)] at h
  simp only [jacmat_mulVec, jacIso_mul]
  exact h

/-! ### Lift -/

def carry (t : ℝ) (z : PS 3) : PS 3 :=
  (iso i j t z.1, (jacIso j i t (iso i j t z.1))ᵀ *ᵥ z.2)

lemma carry_cd : ContDiff ℝ ∞ (uncurry (carry i j)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × PS 3 => iso i j p.1 p.2.1) :=
    (iso_joint i j).comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact h.prodMk (((jacIso_cd j i).comp (contDiff_fst.prodMk h)).matrix_transpose.matrix_mulVec
    contDiff_snd.snd)

lemma carry_inv (t z) : carry j i t (carry i j t z) = z := by
  simp only [carry, iso_left, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, jacIso_inv]
  simp

lemma carry_zero (z) : carry i j 0 z = z := by
  simp [carry, iso_zero, jacIso_zero]

lemma carry_one : carry i j 1 = jumpP i j := rfl

lemma carry_add (t x ξ k) : carry i j t (x + grid k, ξ) =
    ((carry i j t (x,ξ)).1 + grid k, (carry i j t (x,ξ)).2) := by
  simp only [carry, iso_add, jacIso_per _ _ _ _ k]

lemma carry_dot (t z v) : (carry i j t z).2 ⬝ᵥ (jacIso i j t z.1 *ᵥ v) = z.2 ⬝ᵥ v := by
  simp only [carry, Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, jacIso_inv, Matrix.one_mulVec]

def field (t : ℝ) (z : PS 3) : PS 3 :=
  (wind i j t z.1, -((jacmat (wind i j t) z.1)ᵀ *ᵥ z.2))

lemma deriv_dot {f g : ℝ → V 3} {v w t}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (v ⬝ᵥ g t + f t ⬝ᵥ w) t := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.mp hf k).mul (hasDerivAt_pi.mp hg k)

lemma carry_reverse_has (t z) :
    HasDerivAt (fun s => carry j i s z) (-field i j t (carry j i t z)) t := by
  have hx := dt_has (iso_diff j i) t z.1
  rw [dt_reverse] at hx
  let y := iso j i t z.1
  let η := fun s => (carry j i s z).2
  let A := jacmat (wind i j t) y
  suffices h : HasDerivAt η (Aᵀ *ᵥ η t) t by
    change HasDerivAt _ (-wind i j t y, - -(Aᵀ *ᵥ η t)) t
    rw [neg_neg]
    exact hx.prodMk h
  have hη : HasDerivAt η (deriv η t) t :=
    ((carry_cd j i).snd.comp (contDiff_id.prodMk contDiff_const) |>.differentiable (by simp) t)
      |>.hasDerivAt
  have he (v) : deriv η t ⬝ᵥ v = (Aᵀ *ᵥ η t) ⬝ᵥ v := by
    have hd := deriv_dot hη (dt_jac_reverse i j t z.1 (jacIso i j t y *ᵥ v))
    have hh : jacIso j i t z.1 * jacIso i j t y = 1 := by
      simpa [y, iso_left] using jacIso_inv i j t y
    rw [Matrix.mulVec_mulVec, hh, Matrix.one_mulVec,
      show (fun s => η s ⬝ᵥ _) = _ from funext (fun s => carry_dot j i s z _)] at hd
    have h := hd.unique (hasDerivAt_const _ _)
    rw [dotProduct_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    rw [h, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  convert hη using 1
  ext k
  simpa using (he (Pi.single k 1)).symm

/-! ### Jet bounds -/

abbrev times : Set ℝ := Icc 0 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → V 3 → E}

lemma slice_bound (hf : ContDiff ℝ ∞ (uncurry f)) (k : ℕ) :
    ∃ C, ∀ t ∈ times, ∀ x, ‖x‖ ≤ 1/2 → jnorm k (f t) x ≤ C := by
  let L := ContinuousLinearMap.inr ℝ ℝ (V 3)
  have hc := contDiff_infty.mp hf k
  have hcomp : IsCompact (times ×ˢ Metric.closedBall (0 : V 3) (1/2)) :=
    isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuous_jnorm.continuousOn
  refine ⟨max 1 ‖L‖ ^ k * C, fun t ht x hx => ?_⟩
  have hg : ContDiff ℝ k (fun p => uncurry f ((t,0) + p)) :=
    hc.comp (contDiff_const.add contDiff_id)
  have h := jnorm_comp_clm (y := x) L hg.contDiffAt
  rw [jnorm_comp_add_left] at h
  have he (y) : (t,0) + L y = (t,y) := by simp [L]
  simp only [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans
    (hC (t,x) ⟨ht, by simpa using hx⟩)) (by positivity))

lemma per_bound (hf : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, TPer (f t)) (k : ℕ) :
    ∃ C, ∀ t ∈ times, ∀ x, jnorm k (f t) x ≤ C := by
  obtain ⟨C, hC⟩ := slice_bound hf k
  refine ⟨C, fun t ht x => ?_⟩
  obtain ⟨l, hl⟩ := exists_norm_add_grid_le x
  have h := hC t ht _ hl
  rwa [← jnorm_comp_add_right, funext (fun y => hp t y l)] at h

lemma iso_per_pull {E : Type*} {f : V 3 → E} (hp : TPer f) (t) :
    TPer (f ∘ iso i j t) := by
  intro x k
  simp only [comp_apply, iso_add, hp _ k]

end

/-!
## Uniform estimates for pullback, scalar case

Put delivery on a path using the isotopy. For scalar fields we check
that pullback agrees with `pullMask` for a fixed compactly supported
mask periodizing to 1. Thus we have precise change-of-variable
identities and boundedness on Sobolev spaces. To get the latter
uniformly on the path, we transfer a jet-norm bound.
-/

section

variable (i j : Disk Y)

/-! ### Periodizing pullbacks -/

private lemma change_bump (t) :
    MaskChange ∞ univ univ (iso i j t) (iso j i t) torBump where
  open_source := isOpen_univ
  open_target := isOpen_univ
  map := mapsTo_univ _ _
  inv_map := mapsTo_univ _ _
  left _ _ := iso_left ..
  right _ _ := iso_left ..
  smooth := ((slice_cd (iso_joint i j) t).of_le (by simp)).contDiffOn
  inv_smooth := ((slice_cd (iso_joint j i) t).of_le (by simp)).contDiffOn
  mask := contDiff_torBump
  compact := compact_torBump
  sub := subset_univ _

private lemma pull_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} (hp : TPer f) (t) :
    pullMask (iso i j t) torBump f = f ∘ iso i j t :=
  (iso_per_pull i j hp t).periodSum_torBump_smul

private lemma adj_bump (t x) :
    adjMask univ (iso i j t) torBump x = jacDet i j t x * torBump (iso i j t x) := by
  rw [adjMask, indicator_univ]
  exact congrArg (· * _) (abs_of_pos (jacDet_pos i j t x))

private lemma adj_bump_sum (t x) :
    HasSum (fun k => adjMask univ (iso i j t) torBump (x + grid k)) (jacDet i j t x) := by
  simp only [adj_bump, iso_add, (jacDet_per i j t).add_grid]
  simpa using (hasSum_torBump (iso i j t x)).mul_left (jacDet i j t x)

private lemma pull_adj_bump {f : V 3 → ℂ} (hp : TPer f) (t) :
    pullMask (iso i j t) (adjMask univ (iso i j t) torBump) f =
      fun x => jacDet i j t x • f (iso i j t x) := by
  funext x
  simp only [pullMask, periodSum, iso_add, hp.add_grid]
  exact ((adj_bump_sum i j t x).smul_const _).tsum_eq

open scoped ComplexConjugate in
lemma kernel_adj (t k l) :
    analyze (osc l ∘ iso i j t) k =
    conj (analyze (fun x => jacDet j i t x • osc k (iso j i t x)) l) := by
  simpa only [pull_bump i j (tper_osc l), pull_adj_bump j i (tper_osc k)] using
    (change_bump i j t).kernel_adj k l

def scalar (t : ℝ) : Op (Λ 3) (Λ 3) :=
  scalarK (fun k l => analyze (osc l ∘ iso i j t) k)

private lemma pull_eq (t) :
    pullMaskK (iso i j t) torBump = scalar i j t := by
  simp only [pullMaskK, pull_bump i j (tper_osc _), scalar]

private lemma scalar_rows (t w) : ByRows w (scalar i j t) :=
  (produces_scalarK _).byRows

lemma scalar_analyze {f : V 3 → ℂ} (hc : Continuous f) (hp : TPer f) (t) :
    scalar i j t (analyze f) = analyze (f ∘ iso i j t) := by
  rw [← pull_eq, (change_bump i j t).pullMaskK_analyze hp hc, pull_bump i j hp]

private lemma adj_kernel_op (t k l) :
    mat (scalar i j t) k l =
      mat (adj (mulOp (fun x => jacDet j i t x) ∘ₗ scalar j i t)) k l := by
  have hc := (continuous_osc k).comp (slice_cd (iso_joint j i) t).continuous
  have hd := (slice_cd (jacDet_cd j i) t).continuous
  rw [mat_adj]
  conv_lhs => rw [scalar, mat_scalarK, kernel_adj]
  rw [mat, LinearMap.comp_apply, ← analyze_osc,
    scalar_analyze _ _ (continuous_osc k) (tper_osc k),
    mulOp_analyze (memLp_tvol (by fun_prop) _) (memLp_tvol hc _)]
  rfl

/-! ### Nonnegative integer orders -/

private lemma l2 :
    ∃ C ≥ 0, ∀ t ∈ times, Bd 1 1 (pullMaskK (iso i j t) torBump) C := by
  obtain ⟨B, hB⟩ := per_bound (jacDet_cd j i) (jacDet_per j i) 0
  refine ⟨√(1*B), by positivity, fun t ht => (change_bump i j t).bd ?_ ?_⟩
  · simp only [abs_of_nonneg (torBump_nonneg _), periodSum_torBump, le_refl, implies_true]
  · intro x
    have h (y) : 0 ≤ adjMask univ (iso j i t) torBump y :=
      adj_bump j i t y ▸ mul_nonneg (jacDet_pos j i t y).le (torBump_nonneg _)
    simp only [abs_of_nonneg (h _), periodSum, (adj_bump_sum j i t x).tsum_eq]
    exact (Real.le_norm_self _).trans ((norm_le_jnorm ..).trans (hB t ht x))

private lemma nat_physical (k : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ times, ∀ {f : V 3 → ℂ} {r}, ContDiff ℝ k f → TorBall (sob k) f r →
      TorBall (sob k) (f ∘ iso i j t) (C * r) := by
  obtain ⟨A, hA, ha⟩ := torBall_jnorm_one 3 k ℂ
  obtain ⟨B, hB, hb⟩ := l2 i j
  obtain ⟨D, hd⟩ := slice_bound (iso_joint i j) k
  let M : ℝ := k.factorial * max 1 D ^ k
  refine ⟨(((↑(3:ℕ)+1)^k * |M|) * B) * A, by positivity, ?_⟩
  intro t ht f r hc hf
  have hj := ha hf hc
  have h := (((change_bump i j t).sends hj.per hj.continuous).torBall hj (hb t ht)).smul M
  rw [pull_bump i j hj.per] at h
  have hi := contDiff_infty.mp (slice_cd (iso_joint i j) t) k
  have hp := iso_per_pull i j hf.per t
  have hp' := iso_per_pull i j hj.per t
  rw [mul_assoc _ A r, mul_assoc _ B, mul_assoc _ |M|]
  apply torBall_of_jnorm_one hp (hc.comp hi)
  refine h.one_dom_real (tper_jnorm hp k) (hc.comp hi).continuous_jnorm fun x => ?_
  obtain ⟨l, hl⟩ := exists_norm_add_grid_le x
  rw [Real.norm_of_nonneg (jnorm_nonneg ..), Pi.smul_apply, ← tper_jnorm hp k x l, ← hp' x l]
  refine (jnorm_comp hc.contDiffAt hi.contDiffAt).trans (le_trans ?_ (Real.le_norm_self _))
  rw [smul_eq_mul, comp_apply, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (hd t ht _ hl)) _) (by positivity))
    (jnorm_nonneg ..)

private lemma bd_nat (k : ℕ) :
    ∃ C, ∀ t ∈ times, Bd (sob k) (sob k) (scalar i j t) C := by
  obtain ⟨C, _, h⟩ := nat_physical i j k
  refine ⟨2 * C, fun t ht => TestBd.bd (fun x hx hb => ?_) (scalar_rows i j t _)⟩
  have hf := hb.torBall_synth hx.summable (sob_at_neg _)
  rw [← analyze_synth hx.summable, scalar_analyze i j hf.continuous hf.per]
  simpa using (h t ht ((hx.fits _).contDiff_synth (lt_add_one _)) hf).analyze_ball

/-! ### Negative and fractional orders -/

private lemma bd_neg (k : ℕ) :
    ∃ C, ∀ t ∈ times, Bd (sob (-k)) (sob (-k)) (scalar i j t) C := by
  let d := fun t x => (jacDet j i t x : ℂ)
  have hc : ContDiff ℝ ∞ (uncurry d) :=
    Complex.ofRealCLM.contDiff.comp (jacDet_cd j i)
  have hp (t) : TPer (d t) := fun x l =>
    congrArg Complex.ofReal (jacDet_per j i t x l)
  obtain ⟨D, hD⟩ := per_bound hc hp k
  obtain ⟨C, hC⟩ := bd_nat j i k
  refine ⟨((2 * (↑(3:ℕ)+1))^k * D) * C, fun t ht => ?_⟩
  rw [sob_neg]
  have hd := bd_mulOp_jet (s := k) (hp t)
    (contDiff_infty.mp (slice_cd hc t) k) (hD t ht) (by simp)
  exact (hd.comp (hC t ht)).adj.congr_mat (scalar_rows i j t _)
    fun k l => (adj_kernel_op i j t k l).symm

lemma bd_scalar (s : ℝ) :
    ∃ C, ∀ t ∈ times, Bd (sob s) (sob s) (scalar i j t) C := by
  obtain ⟨k, hk⟩ := exists_nat_ge |s|
  obtain ⟨A, hA⟩ := bd_neg i j k
  obtain ⟨B, hB⟩ := bd_nat i j k
  exact ⟨max A B, fun t ht => ((hA t ht).mono (le_max_left ..)).sob_interval
    ((hB t ht).mono (le_max_right ..)) (Icc_subset_uIcc (abs_le.mp hk))⟩

end

/-!
## Pulling along the isotopy

The path from identity to `deliver` and its basic operation on Fourier arrays.
-/

section

variable (i j : Disk Y) {I : Type} [Fintype I]
open Classical

def pull (t : ℝ) : FOp 3 I I :=
  matK (fun k l => analyze (osc l ∘ iso i j t) k • (1 : Matrix I I ℂ))

lemma pull_one : pull (I := I) i j 1 = deliver i j := by rw [deliver]; rfl

private lemma pull_id {t} (h : ∀ x, iso i j t x = x) :
    pull (I := I) i j t = .id := by
  simp only [pull, show iso i j t = id from funext h, comp_id, analyze_osc]
  rw [matK_diag (fun _ => 1)]
  exact mmulOp_one

lemma pull_zero : pull (I := I) i j 0 = .id :=
  pull_id i j (iso_zero i j)

lemma pull_self (t) : pull (I := I) i i t = .id :=
  pull_id i i (iso_self i t)

lemma entry_pull (t) (a b : I) :
    entry (pull i j t) a b = if a = b then scalar i j t else 0 := by
  by_cases h : a = b
  · simp [pull, entry_matK, h, scalar]
  · simp [pull, entry_matK, h]
    exact map_zero (scalarK (n := 3))

lemma pull_real (t) (x : FSeq 3 I) :
    vflipConj (pull i j t x) = pull i j t (vflipConj x) := by
  rw [pull, vflipConj_matK]
  congr 2
  ext k l a b
  have h : star (osc (-l) ∘ iso i j t) = osc l ∘ iso i j t := by
    funext y; simp [conj_osc]
  by_cases hab : a = b
  · simp only [hab, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, ← flipConj_apply, flipConj_analyze, h]
  · simp [hab]

lemma pull_vanalyze (t) {f : V 3 → Arr I} (hc : Continuous f) (hp : TPer f) :
    pull i j t (vanalyze f) = vanalyze (f ∘ iso i j t) := by
  apply pr_ext
  intro a
  rw [pr_eq_sum_entry, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [entry_pull, ite_eq_left rfl, pr_vanalyze, pr_vanalyze]
    exact scalar_analyze _ _ ((continuous_apply a).comp hc)
      (fun x k => congrFun (hp x k) a) t
  · intro b _ hb
    rw [entry_pull, ite_eq_right (Ne.symm hb)]
    rfl

lemma bd_pull (s) :
    ∃ C, ∀ t ∈ times, Bd (vsob s) (vsob s) (pull (I := I) i j t) C := by
  obtain ⟨A, ha⟩ := bd_scalar i j s
  refine ⟨_, fun t ht => Bd.of_entry' (w := sob s) (z := sob s) (c := A) fun a b => ?_⟩
  rw [entry_pull]
  split
  · exact ha t ht
  · exact Bd.zero.mono (ha t ht).nonneg

variable {t s : ℝ}

lemma pull_maps (ht : t ∈ times) (s) :
    Maps (vsob s) (vsob s) (pull (I := I) i j t) :=
  let ⟨_, h⟩ := bd_pull i j s; (h t ht).maps

lemma vsynth_pull (ht : t ∈ times) {x : FSeq 3 I} (hx : Fits (vsob 2) x) :
    vsynth (pull i j t x) = vsynth x ∘ iso i j t := by
  have hc := continuous_vsynth (summable_two hx)
  have hp := tper_vsynth x
  have h := pull_vanalyze i j t hc hp
  rw [vanalyze_vsynth' (summable_two hx)] at h
  rw [h, vsynth_vanalyze (iso_per_pull i j hp t)
    (hc.comp (slice_cd (iso_joint i j) t).continuous)]
  rw [← h]
  exact summable_two ((pull_maps i j ht 2).ap hx)

lemma pull_inv (ht : t ∈ times) {x : FSeq 3 I} (hx : Fits (vsob s) x) :
    pull i j t (pull j i t x) = x := by
  refine eq_of_cont ((pull_maps i j ht s).comp (pull_maps j i ht s)) .id hx
    fun f hc hp => ?_
  rw [LinearMap.comp_apply, pull_vanalyze _ _ _ hc hp, pull_vanalyze _ _ _
    (hc.comp (slice_cd (iso_joint j i) t).continuous) (iso_per_pull j i hp t),
    LinearMap.id_apply]
  exact congrArg vanalyze (funext fun x => congrArg f (iso_left i j t x))

def mode (p : Λ 3 × I) (x : V 3) : Arr I :=
  fun a => if a = p.2 then osc p.1 x else 0

private lemma analyze_zero : analyze (fun _ : V 3 => 0) = 0 := map_zero analyze

omit [Fintype I] in
lemma mode_vanalyze (p : Λ 3 × I) : vanalyze (mode p) = unit p := by
  rcases p with ⟨k,a⟩
  funext ⟨l,b⟩
  rw [vanalyze_apply, unit_apply]
  by_cases h : b = a
  · simp [mode, h, analyze_osc, unit_apply]
  · simp [mode, h, analyze_zero]

omit [Fintype I] in
lemma mode_per (p : Λ 3 × I) : TPer (mode p) := by
  intro x k
  funext a
  simp only [mode, tper_osc _ _ _]

lemma mode_cd (p : Λ 3 × I) : ContDiff ℝ ∞ (mode p) := by
  refine contDiff_pi.mpr fun a => ?_
  by_cases h : a = p.2
  · simpa [mode, h] using contDiff_osc p.1 (k := ∞)
  · simp [mode, h, contDiff_const]

lemma adj_pull (ht : t ∈ times) {x : FSeq 3 I} (hx : Fits (vsob s) x) :
    adj (pull i j t) x = byField (jacDet j i t) (pull j i t x) := by
  have ha := (pull_maps i j (I := I) ht (-s)).adj
  rw [vsob_neg, inv_inv] at ha
  have hd := slice_cd (jacDet_cd j i) t
  refine ha.eq_of_mat ((byField_maps hd (jacDet_per j i t) s).comp
    (pull_maps j i ht s)).byRows (fun ⟨l,b⟩ ⟨k,a⟩ => ?_) hx
  have hc := (mode_cd (k,a)).continuous
  conv_rhs => rw [mat]
  rw [mat_adj, LinearMap.comp_apply, ← mode_vanalyze,
    pull_vanalyze j i t hc (mode_per _), byField_vanalyze hd.continuous
      (hc.comp (slice_cd (iso_joint j i) t).continuous), vanalyze_apply,
    pull, mat_matK, kernel_adj]
  by_cases h : a = b
  · simp [mode, h]
  · simp [mode, h, Ne.symm h, analyze_zero]

end

/-!
## The transport generator

`gen` is the first-order operator “wind · ∂”, with exact symbol `gust`.
We compute both path derivatives, entrywise, and the principal
commutator action on symbols.
-/

section

open Classical

variable (i j : Disk Y) {I J : Type} [Fintype I] [Fintype J]

def action (t : ℝ) (z : PS 3) : ℝ := wind i j t z.1 ⬝ᵥ z.2

def gust (I : Type) (t : ℝ) : MSym 3 I I :=
  fun z => (Complex.I * action i j t z) • 1

def gen (t : ℝ) : FOp 3 I I :=
  qt 0 (gust i j I t)

lemma gen_eq (t) :
    gen (I := I) i j t =
      ∑ k, byField (fun x => wind i j t x k) ∘ₗ vdiffOp k := by
  let f (k) (x) : Matrix I I ℂ := (wind i j t x k : ℂ) • 1
  let g (k) (ξ : V 3) : Matrix I I ℂ := (Complex.I * ξ k) • 1
  have e : gust i j I t = ∑ k, (fun z => f k z.1 * g k z.2) := by
    funext z
    simp only [gust, action, dotProduct, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_smul,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, mul_left_comm]
    unfold f g
    rw [Matrix.smul_mul, one_mul, smul_smul]
  rw [gen, e, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← qt_zero_comp_mmulOp (fun z => f k z.1) (g k), qt_position,
    ← qt_freq 0 (g k)]
  unfold g
  rw [qt_diag 0 (fun ξ => Complex.I * ξ k)]
  rw [byField]
  rfl

lemma gen_analyze (t) {f : V 3 → Arr I} (hc : ContDiff ℝ ∞ f) (hp : TPer f) :
    gen i j t (vanalyze f) =
      vanalyze (fun x => fderiv ℝ f x (wind i j t x)) := by
  have e : (fun x => fderiv ℝ f x (wind i j t x)) =
      ∑ k, (fun x => wind i j t x k • pd k f x) := by
    funext x
    rw [fderiv_apply_eq_sum_pd, Finset.sum_apply]
  rw [gen_eq, LinearMap.sum_apply, e, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.comp_apply, ← vanalyze_pd hp (hc.of_le (by simp))]
  exact byField_vanalyze
    (continuous_pi_iff.mp (slice_cd (wind_cd i j) t).continuous k)
    (hc.pd (m := ∞) k (by simp)).continuous

private def wave (p : Λ 3 × I) (t : ℝ) : V 3 → Arr I := mode p ∘ iso i j t

private lemma wave_cd (p : Λ 3 × I) : ContDiff ℝ ∞ (uncurry (wave i j p)) :=
  (mode_cd p).comp (iso_joint i j)

private lemma dt_wave (p : Λ 3 × I) (t x) :
    dt (wave i j p) t x =
      fderiv ℝ (mode p) (iso i j t x) (dt (iso i j) t x) :=
  (dt_has ((wave_cd i j p).differentiable (by simp)) t x).unique
    (((mode_cd p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (dt_has (iso_diff i j) t x))

private lemma wave_entry (B : ℝ → FOp 3 I I)
    (h : ∀ p t, B t (unit p) = vanalyze (dt (wave i j p) t)) :
    EntryDerivOn times (pull i j) B := by
  intro q p t ht
  have e (s) : mat (pull i j s) q p = vanalyze (wave i j p s) q := by
    rw [mat, ← mode_vanalyze, pull_vanalyze i j s (mode_cd p).continuous (mode_per p)]
    rfl
  simp only [e]
  rw [mat, h]
  have hc := wave_cd i j p
  exact vanalyze_param_deriv isPreconnected_Icc hc.continuous.continuousOn
    (dt_cd (n := ∞) hc (by simp)).continuous.continuousOn
    (fun s _ x => (dt_has (hc.differentiable (by simp)) s x).hasDerivWithinAt) ht q

lemma pull_entry :
    EntryDerivOn times (pull (I := I) i j) (fun t => gen i j t ∘ₗ pull i j t) := by
  apply wave_entry
  intro p t
  rw [LinearMap.comp_apply, ← mode_vanalyze, pull_vanalyze i j t (mode_cd p).continuous
    (mode_per p), gen_analyze i j t ((mode_cd p).comp (slice_cd (iso_joint i j) t))
    (iso_per_pull i j (mode_per p) t)]
  congr 1
  funext x
  rw [dt_wave, dt_forward,
    fderiv_comp x ((mode_cd p).differentiable (by simp) _) (iso_slice_diff i j t x)]
  rfl

lemma reverse_entry :
    EntryDerivOn times (pull (I := I) j i) (fun t => -(pull j i t ∘ₗ gen i j t)) := by
  apply wave_entry
  intro p t
  let f := fun x => fderiv ℝ (mode p) x (wind i j t x)
  have hc : Continuous f :=
    ((mode_cd p).continuous_fderiv (by simp)).clm_apply
      (slice_cd (wind_cd i j) t).continuous
  have hp : TPer f := by
    intro x k
    simp only [f, (mode_per p).fderiv.add_grid, (wind_per i j t).add_grid]
  rw [LinearMap.neg_apply, LinearMap.comp_apply, ← mode_vanalyze,
    gen_analyze i j t (mode_cd p) (mode_per p), pull_vanalyze j i t hc hp, ← map_neg]
  congr 1
  funext x
  rw [dt_wave, dt_reverse, map_neg]
  rfl

/-! ### Symbolic generator -/

lemma action_cd : ContDiff ℝ ∞ (uncurry (action i j)) :=
  ((wind_cd i j).comp (contDiff_fst.prodMk contDiff_snd.fst)).dotProduct contDiff_snd.snd

lemma gust_cd : ContDiff ℝ ∞ (uncurry (gust i j I)) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (action_cd i j))).smul contDiff_const

private lemma d_gust (t z u v) :
    fderiv ℝ (gust i j I t) z (u,v) = (Complex.I *
      ↑((field i j t z).1 ⬝ᵥ v - (field i j t z).2 ⬝ᵥ u)) • 1 := by
  have line (a b : V 3) : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have h₁ := ((slice_cd (gust_cd (I := I) i j) t).differentiable (by simp) _)
    |>.hasFDerivAt.comp_hasDerivAt 0 ((line z.1 u).prodMk (line z.2 v))
  have h₂ := ((slice_cd (wind_cd i j) t).differentiable (by simp) _)
    |>.hasFDerivAt.comp_hasDerivAt 0 (line z.1 u)
  have h := h₁.unique
    (((deriv_dot h₂ (line z.2 v)).ofReal_comp.const_mul Complex.I).smul_const 1)
  simp only [zero_smul, add_zero, Prod.mk.eta, comp_apply] at h
  rw [h]
  simp only [field, neg_dotProduct, sub_neg_eq_add, Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec, jacmat_mulVec, dotProduct_comm z.2, add_comm]

private lemma px_gust (t k z) :
    px k (gust i j I t) z = (Complex.I * (-↑((field i j t z).2 k))) • 1 := by
  simp [px, d_gust]

private lemma pf_gust (t k z) :
    pξ k (gust i j I t) z = (Complex.I * ↑((field i j t z).1 k)) • 1 := by
  simp [pξ, d_gust]

private lemma phase_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : PS 3 → E) (z d : PS 3) :
    fderiv ℝ a z d = ∑ k, (d.1 k • px k a z + d.2 k • pξ k a z) := by
  simp only [px, pξ, ← map_smul, ← map_add, ← map_sum]
  congr 1
  ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Degree k commutator symbol on a single slice. -/
def bracket (k : ℕ) (t : ℝ) (a : MSym 3 I J) : MSym 3 I J :=
  mixTerm (.comp 0 0 0) k (gust i j J t) a - mixTerm (.comp 0 0 0) k a (gust i j I t)

lemma bracket_zero (t) (a : MSym 3 I J) :
    bracket i j 0 t a = 0 := by
  funext z
  simp [bracket, mixTerm_zero, gust, Matrix.smul_mul, Matrix.mul_smul]

lemma bracket_one (t) (a : MSym 3 I J) (z) :
    bracket i j 1 t a z = fderiv ℝ a z (field i j t z) := by
  rw [bracket, Pi.sub_apply, mixTerm_one, mixTerm_one, mixD, mixD, ← Finset.sum_sub_distrib,
    phase_eval]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Mix.comp, px_gust, pf_gust, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← mul_assoc]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Motion
