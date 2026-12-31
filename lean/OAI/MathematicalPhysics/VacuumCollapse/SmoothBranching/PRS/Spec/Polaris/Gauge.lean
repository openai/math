module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Volterra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Bulk

/-!
# Putting the interior fields in EF gauge

We add a symmetrized gradient. At fixed scaling and angular cutoff, the
gauge covector obeys an ordinary **regular** ODE, right up to the cone.
This is convenient both for choosing entire generating data in the
interior and for working backwards from the cone to realize data there.
The condition at the axis has nothing to do with this ODE: the gauge need
not be imposed near the axis, so we can cut off there.

## Notation

Everything is at scaling frequency z, with s=z+1; our radial variable x
is related by x=-2/y to the EF panel variable y. It runs from 0 to 1
(center to light cone). We only try to gauge fix **away** from x=0. We
read off homogeneous fields in the moving null frame P at the ray
representative (`Polaris.ray`) as in Bulk.

* `Data` for covectors: slots (w, n, screen) with w, n the second and first
  columns of P.
* `Source`: metric slots ((ww, nw, wA), (atr, nn, nA), tf), with atr half
  angular trace. Our gauge conditions are ww=0, wA=0, nw=atr; see `fit`.

Summary of names:

* `Extension`: homogeneous Cartesian covector ξ of degree s with prescribed
  readout X on a strip.
* `rate`, `load`, `report`: algebra for the gauge ODE. With J the slots of
  Poisson field plus `load` X, we solve X' = `rate` J. Adding the strain of
  the extension to the Poisson field gives a field with slots
  `fit` (`report` J). See `regulated_total` for this calculation,
  `Flow`, `cargo`, `answer` for the solution.
* `port`: lookup of EF state at y=-4 (`crest`) from kit and X(crest),
  holomorphic on the full plane. Via `manifest` J(crest) and
  `manifestPrime` J'(crest).
* `launch`: the actual seeding family of EF states; see `Polaris.Seeds`.
  Solvability and vacuum tests, and special normalization at cutoff zero,
  here. The high-frequency estimate
  follows in the final section of this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Filter Matrix MeasureTheory Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo Aligned SOBo
sb_fix_matrix

-- Instance shortcuts, same caveats as FastInstances; for this file's normed spaces.

namespace Quick
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

scoped instance (priority := 1300) : IsScalarTower ℂ ℂ E := by infer_instance
scoped instance (priority := 1300) : SMulCommClass ℂ ℂ E := by infer_instance
scoped instance (priority := 1300) : ContinuousConstSMul ℂ E := by infer_instance
@[reducible] scoped instance (priority := 1300) : DistribMulAction ℂ E := by infer_instance

variable [NormedSpace ℝ E]
scoped instance (priority := 1300) : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := 1300) : SMulCommClass ℝ ℂ E := by infer_instance
scoped instance (priority := 1300) : SMulCommClass ℂ ℝ E := by infer_instance

end Quick

open scoped Quick

open ContinuousLinearMap (fst snd)
open Sphere.SO (ang)

variable {m : ℕ}

/-! ## Covectors as angular data

For `Data`, slot order (w,n,screen), opposite to matrix row order on
the first two. -/

def embed : Data m →L[ℂ] Row m :=
  row4L (c0.comp ((fst ..).comp (snd ..))) (c0.comp (fst ..))
    fun i => (c1 i).comp ((snd ..).comp (snd ..))

theorem embed_eq (u : Data m) :
    embed u = row4 (c0 u.2.1) (c0 u.1) (fun i => c1 i u.2.2) :=
  row4L_apply ..

theorem eval_emb (u : Data m) (g : SO) :
    (fun i => embed u i g) = row4 (u.2.1 g) (u.1 g) (u.2.2 g) := by
  funext i
  cases i using frame_cases <;> simp [embed_eq]

def write (g : SO) : Row m →L[ℂ] CV 4 :=
  ContinuousLinearMap.pi (second g)

theorem write_eq (u : Row m) (g : SO) :
    write g u = (fun a => u a g) ᵥ* complexMat (Q g) :=
  funext fun _ => second_apply ..

theorem write_P (u : Row m) (g : SO) :
    write g u ᵥ* complexMat (P g) = fun a => u a g := by
  rw [write_eq, vecMul_vecMul, ← complexMat_mul, qp, complexMat_one, vecMul_one]

theorem row_rotate (n w : ℂ) (A : CV 2) (M : Mat 2 2) :
    row4 n w A ᵥ* complexMat (angBlock M) = row4 n w (A ᵥ* complexMat M) := by
  have ez : angBlock M 0 = pack4 1 0 0 := rfl
  have eo : angBlock M 1 = pack4 0 1 0 := rfl
  have ea (i : Tang) : angBlock M (eye i) = pack4 0 0 (M i) := blocks_succ_succ ..
  have ey a b v j : pack4 a b v (eye j) = v j := rfl
  funext i
  cases i using frame_cases <;> simp [vecMul, dotProduct, frame_sum, ez, eo, ea, ey]

theorem write_frame (u : Data m) {g h : SO} (e : ang g = ang h) :
    write g (embed u) = write h (embed u) := by
  have eq : Q g = angBlock (SO.rel g h) * Q h := by
    rw [← qp_rel e, Matrix.mul_assoc, pq, Matrix.mul_one]
  rw [write_eq, write_eq, eq, complexMat_mul, ← vecMul_vecMul, eval_emb, eval_emb,
    row_rotate, ← rel, ← mulVec_transpose (rel g h),
    u.1.frame e, u.2.1.frame e, u.2.2.frame e]

theorem write_poly (u : Row m) : APoly (m+1) (fun g => write g u) := by
  refine IsPoly.pi fun _ => ?_
  simp only [write_eq, vecMul, dotProduct, complexMat_apply]
  exact IsPoly.sum fun _ _ => (u _).poly.mul (poly_Q_entry _ _).ofReal

/-! ## Homogeneous extensions -/

def reach : Set ℝ := Ioo (1/4) 1

theorem strip_reach {x} (h : x ∈ strip) : x ∈ reach :=
  ⟨lt_trans (by norm_num) h.1, h.2⟩

structure Extension (s : ℂ) (X : ℝ → Data m) (ξ : V 4 → CV 4) : Prop where
  smooth : ∀ p ∈ island, ContDiffAt ℝ ∞ ξ p
  scale : ∀ p ∈ island, ∀ t : ℝ, ξ (Real.exp t • p) = Complex.exp (s*t) • ξ p
  value : ∀ x ∈ strip, ∀ g, ξ (ray x g) = write g (embed (X x))

namespace Extend
open SmoothBranching.Extensions

def time (p : V 4) := p 0 + rad (sp p)

def ratio (p : V 4) := 2 * rad (sp p) / time p

def cutoff (x : ℝ) := Real.smoothTransition (10*x-3)

def choose (w : V 3) : SO :=
  if h : rad w = 1 then (SO.exists_ang h).choose else 1

def weight (s : ℂ) (p : V 4) := Complex.exp (s * Real.log (time p))

def field (s : ℂ) (X : ℝ → Data m) (p : V 4) : CV 4 :=
  weight s p • cutoff (ratio p) • write (choose (dir (sp p))) (embed (X (ratio p)))

variable {p : V 4}

theorem pos (hp : p ∈ island) : 0 < time p := by
  have e : rad (sp p) < p 0 := hp
  exact add_pos_of_pos_of_nonneg ((rad_nonneg _).trans_lt e) (rad_nonneg _)

theorem small (hp : p ∈ island) : ratio p < 1 := by
  rw [ratio, div_lt_one (pos hp), time, two_mul]
  exact add_lt_add_left hp _

theorem ct (hp : p ∈ island) : ContinuousAt ratio p := by
  have h := (continuous_rad.comp continuous_sp).continuousAt (x := p)
  exact (continuousAt_const.mul h).div (((continuous_apply _).continuousAt).add h)
    (pos hp).ne'

theorem cdtime (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ time p :=
  (contDiffAt_apply ..).add ((contDiffAt_rad hp).comp p contDiff_sp.contDiffAt)

theorem cdratio (hp : p ∈ island) (ne : sp p ≠ 0) : ContDiffAt ℝ ∞ ratio p :=
  (contDiffAt_const.mul ((contDiffAt_rad ne).comp p contDiff_sp.contDiffAt)).div
    (cdtime ne) (pos hp).ne'

theorem cdweight (s : ℂ) (hp : p ∈ island) (ne : sp p ≠ 0) :
    ContDiffAt ℝ ∞ (weight s) p :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt p
    ((cdtime ne).log (pos hp).ne'))).cexp

theorem chosen {w : V 3} (hw : rad w = 1) : ang (choose w) = w := by
  rw [choose, dite_eq_left hw]
  exact (SO.exists_ang hw).choose_spec

theorem section_exists (ne : sp p ≠ 0) :
    ∃ k : V 4 → SO, ContDiffAt ℝ ∞ (fun q => (k q).val) p ∧
      ∀ᶠ q in 𝓝 p, ang (choose (dir (sp q))) = ang (k q) := by
  let w : V 4 → V 3 := fun q => dir (sp q)
  have wd : ContDiffAt ℝ ∞ w p := (contDiffAt_dir ne).comp p contDiff_sp.contDiffAt
  obtain ⟨g, eg⟩ := SO.exists_ang (show rad (w p) = 1 from rad_dir ne)
  have nz : 1 + ang g ⬝ᵥ w p ≠ 0 := by rw [← eg, SO.dot_ang]; norm_num
  have c : Continuous (fun v => 1 + ang g ⬝ᵥ v) :=
    continuous_const.add (continuous_const.dotProduct continuous_id')
  refine ⟨fun q => g * SO.r (SO.proj g (w q)),
    contDiffAt_const.matrix_mul (SO.contDiff_r.comp_contDiffAt p
      ((SO.contDiffAt_proj _ nz).comp p wd)), ?_⟩
  filter_upwards [(c.continuousAt.comp wd.continuousAt).eventually_ne nz,
    continuous_sp.continuousAt.eventually_ne ne] with q nq sq
  exact (chosen (rad_dir sq)).trans (SO.param_proj _ (rad_dir sq) nq).symm

theorem write_cd (ne : sp p ≠ 0) {u : V 4 → Data m} (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (fun q => write (choose (dir (sp q))) (embed (u q))) p := by
  obtain ⟨k,kd,ke⟩ := section_exists ne
  have h : ContDiffAt ℝ ∞ (fun q => write (k q) (embed (u q))) p :=
    IsPoly.contDiffAt_eval (a := fun q g => write g (embed (u q)))
      (Eventually.of_forall fun _ => write_poly _)
      (fun g => (((write g).comp embed).restrictScalars ℝ).contDiff.comp_contDiffAt p hu)
      (fun _ => kd.matrix_elem _ _)
  exact h.congr_of_eventuallyEq (ke.mono fun _ e => write_frame _ e)

theorem smooth (s : ℂ) {X : ℝ → Data m}
    (h : ∀ x ∈ reach, ContDiffAt ℝ ∞ X x) (hp : p ∈ island) :
    ContDiffAt ℝ ∞ (field s X) p := by
  by_cases r : 1/4 < ratio p
  · have ne : sp p ≠ 0 := by
      intro e
      rw [ratio, e, rad_zero, mul_zero, zero_div] at r
      norm_num at r
    have cut : ContDiff ℝ ∞ cutoff := Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have d := cdratio hp ne
    exact (cdweight s hp ne).smul ((cut.comp_contDiffAt p d).smul
      (write_cd ne ((h _ ⟨r,small hp⟩).comp p d)))
  refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
  filter_upwards [(ct hp).eventually_lt_const (show ratio p < 0.3 by linarith)] with q hq
  rw [field, cutoff, Real.smoothTransition.zero_of_nonpos, zero_smul, smul_zero]
  linarith only [hq]

theorem build (s : ℂ) {X : ℝ → Data m} (h : ∀ x ∈ reach, ContDiffAt ℝ ∞ X x) :
    Extension s X (field s X) where
  smooth _ := smooth s h
  scale p hp t := by
    have e := Real.exp_pos t
    have a : time (Real.exp t • p) = Real.exp t * time p := by
      rw [time, sp_smul, rad_smul, abs_of_pos e, time, mul_add]; rfl
    have b : ratio (Real.exp t • p) = ratio p := by
      rw [ratio, a, sp_smul, rad_smul, abs_of_pos e, mul_left_comm,
        mul_div_mul_left _ _ e.ne']
      rfl
    rw [field, field, weight, weight, a, Real.log_mul e.ne' (pos hp).ne', Real.log_exp,
      Complex.ofReal_add, mul_add, Complex.exp_add, b, sp_smul, dir_smul e, mul_smul]
  value x hx g := by
    have d := half_pos (strip_pos hx)
    have r := (rad_ray x g).trans (abs_of_pos d)
    have t : time (ray x g) = 1 := by rw [time, r, ray, tx_zero, sub_add_cancel]
    have a : ratio (ray x g) = x := by rw [ratio, r, t]; ring
    rw [field, a, weight, t, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul, cutoff, Real.smoothTransition.one_of_one_le, one_smul, ray, sp_tx,
      dir_smul d, dir_eq (SO.rad_ang _)]
    · exact write_frame _ (chosen (SO.rad_ang _))
    · linarith only [hx.1]

end Extend

/-! ## Computing gradient in the moving frame -/

theorem ray_eq (x) (g) : ray x g = (1/2 : ℝ) • (P g).col 0 - (1-x) • (P g).col 1 := by
  rw [col_P_zero, col_P_one, ray]
  funext a
  cases a using Fin.cases <;> simp <;> ring

theorem deriv_ray (x) (g) :
    HasDerivAt (fun x => ray x g) ((P g).col 1) x := by
  simp_rw [ray_eq]
  simpa using ((((hasDerivAt_id' x).const_sub 1).smul_const ((P g).col 1)).const_sub
    ((1/2 : ℝ) • (P g).col 0))

theorem deriv_ray_swing (x) (g) (i) :
    HasDerivAt (fun t => ray x (g * swing i t)) ((x/2) • (P g).col (eye i)) 0 := by
  rw [col_P_eye, hasDerivAt_pi]
  intro a
  cases a using Fin.cases with
  | zero =>
    rw [Pi.smul_apply, tx_zero, smul_zero]
    exact hasDerivAt_const _ _
  | succ a => exact (hasDerivAt_pi.mp (deriv_ang g i) a).const_smul (x/2)

/-- n-derivative from w-derivative by homogeneity. -/
def nav (s x : ℂ) (u v : Data m) : Data m :=
  (2 : ℂ) • (s • u + (1-x) • v)

theorem scal {E : Type} [AddCommGroup E] [Module ℂ E] [SMul ℝ E]
    [IsScalarTower ℝ ℂ E] (x : ℝ) (u : E) :
    (x : ℂ) • u = x • u := IsScalarTower.algebraMap_smul ℂ x u

namespace Extension

variable {s : ℂ} {X : ℝ → Data m} {ξ : V 4 → CV 4} (h : Extension s X ξ)
include h

theorem solves : Solves (s-1) (strain ξ) := by
  refine solves_strain h.smooth fun p hp t => ?_
  rw [h.scale p hp, ← scal, Complex.ofReal_exp, ← mul_smul, ← Complex.exp_add, sub_mul,
    one_mul, add_sub_cancel]

theorem euler {p} (hp : p ∈ island) : fderiv ℝ ξ p p = s • ξ p := by
  have d := (h.smooth p hp).differentiableAt (by simp)
  have a := Real.hasDerivAt_exp 0 |>.smul_const p
  rw [Real.exp_zero, one_smul] at a
  have e := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)
  simp only [Function.comp_def, h.scale p hp] at e
  apply e.unique
  apply HasDerivAt.smul_const
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul s).cexp

variable {x : ℝ} {v : Data m}

theorem diff (hx : x ∈ strip) (g : SO) :
    DifferentiableAt ℝ ξ (ray x g) :=
  (h.smooth _ (ray_mem (strip_inner hx) g)).differentiableAt (by simp)

theorem der_w (hx : x ∈ strip) (d : HasDerivAt X v x) (g : SO) :
    fderiv ℝ ξ (ray x g) ((P g).col 1) = write g (embed v) := by
  apply ((h.diff hx g).hasFDerivAt.comp_hasDerivAt x (deriv_ray x g)).unique
  exact ((((write g).comp embed).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x d)
    |>.congr_of_eventuallyEq
      ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hx)).mono fun _ e => h.value _ e g)

theorem der_n (hx : x ∈ strip) (d : HasDerivAt X v x) (g : SO) :
    fderiv ℝ ξ (ray x g) ((P g).col 0) = write g (embed (nav s x (X x) v)) := by
  have r : (P g).col 0 = (2 : ℝ) • (ray x g + (1-x) • (P g).col 1) := by
    rw [ray_eq, sub_add_cancel, smul_smul]; norm_num
  rw [r, map_smul, map_add, h.euler (ray_mem (strip_inner hx) g), map_smul, h.der_w hx d,
    h.value x hx, ← scal, ← scal (1-x), Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  simp only [nav, map_smul, map_add]

theorem der_eye (hx : x ∈ strip) (g : SO) (i) :
    fderiv ℝ ξ (ray x g) ((P g).col (eye i)) =
      write g ((2/(x : ℂ)) • horiz i (embed (X x))) := by
  have e := (h.diff hx g).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (deriv_ray_swing x g i) (by simp)
  simp only [map_smul, Function.comp_def, h.value x hx] at e
  have a : HasDerivAt (fun t => write (g * swing i t) (embed (X x)))
      (write g (horiz i (embed (X x)))) 0 :=
    hasDerivAt_pi.mpr fun b => deriv_second g i _ b
  rw [map_smul, ← e.unique a, ← scal, Complex.ofReal_div, Complex.ofReal_ofNat, smul_smul,
    ← inv_div (x : ℂ) 2, inv_mul_cancel₀ (div_ne_zero (cne (strip_pos hx)) (by simp)), one_smul]

end Extension

def screen : Data m →L[ℂ] Cloth m :=
  row4L 0 0 fun i => (horiz i).comp embed

theorem screen_eq (u : Data m) :
    screen u = row4 0 0 (fun i => horiz i (embed u)) := row4L_apply ..

def radial (n w : Data m) : Cloth m := row4 (embed n) (embed w) 0

def gradient (s x : ℂ) (u v : Data m) : Cloth m :=
  radial (nav s x u v) v + (2/x) • screen u

def sym : M4 →L[ℂ] M4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => H + Hᵀ
      map_add' := by intros; rw [transpose_add, add_add_add_comm]
      map_smul' := by intros; rw [transpose_smul, ← smul_add]; rfl }

theorem sym_eq (H) : sym H = H + Hᵀ := rfl

theorem pull_sym (A : Mat 4 4) (H : M4) :
    pullC A (sym H) = sym (pullC A H) := by
  rw [sym_eq, map_add, sym_eq, pullC_apply, pullC_apply, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc _ Hᵀ]

def jac (ξ : V 4 → CV 4) (p : V 4) : M4 :=
  Matrix.of fun i j => pd i ξ p j

theorem pull_jac (ξ : V 4 → CV 4) (p : V 4) (A : Mat 4 4) (i) :
    pullC A (jac ξ p) i = fderiv ℝ ξ p (A.col i) ᵥ* complexMat A := by
  have e : ((complexMat A)ᵀ * jac ξ p) i = fderiv ℝ ξ p (A.col i) := by
    funext j
    rw [mul_apply, fderiv_apply_eq_sum_pd, Finset.sum_apply]
    rfl
  rw [← e]; rfl

theorem Extension.grad {s : ℂ} {X : ℝ → Data m} {ξ}
    (h : Extension s X ξ) {x} (hx : x ∈ strip) {v}
    (d : HasDerivAt X v x) (g : SO) :
    pullC (P g) (strain ξ (ray x g)) = sym (read g (gradient s x (X x) v)) := by
  have e (a) : fderiv ℝ ξ (ray x g) ((P g).col a) =
      write g (gradient s x (X x) v a) := by
    cases a using frame_cases <;>
      simp only [h.der_n hx d, h.der_w hx d, h.der_eye hx, gradient, radial, screen_eq,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, row4_zero, row4_one, row4_eye,
        smul_zero, add_zero, zero_add]
  change pullC _ (sym (jac _ _)) = _
  rw [pull_sym]
  refine congrArg sym (Matrix.ext fun a b => ?_)
  rw [pull_jac, e, write_P]
  rfl

/-! ## Strain as a `Source` -/

def bundle : Cloth m →L[ℂ] Source m :=
  (Source.pick m).comp (ContinuousLinearMap.pi fun g => sym.comp (read g))

theorem bundle_eq (c : Cloth m) :
    bundle c = Source.pick m (fun g => sym (read g c)) := rfl

theorem Extension.slots {s : ℂ} {X : ℝ → Data m} {ξ}
    (h : Extension s X ξ) {x} (hx : x ∈ strip) {v}
    (d : HasDerivAt X v x) (g : SO) :
    Source.eval g (bundle (gradient s x (X x) v)) =
      pullC (P g) (strain ξ (ray x g)) := by
  rw [bundle_eq, h.grad hx d]
  refine Source.eval_pick (poly_post sym (poly_read _)) ?_ ?_ g
  · intro k
    rw [sym_eq, Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]
  · intro k l e
    rw [← h.grad hx d, ← h.grad hx d, swap_frame e, ray, ray, e]

/-- Radial part of strain. -/
def longitudinal (n w : Data m) : Source m :=
  (((2 : ℂ) • w.1, n.1 + w.2.1, w.2.2), (0, (2 : ℂ) • n.2.1, n.2.2), 0)

theorem radial_eval (n w : Data m) (g) :
    sym (read g (radial n w)) = Source.eval g (longitudinal n w) := by
  rw [source_grid, longitudinal]
  simp only [Angular.zero_apply, Angular.smul_apply, Angular.add_apply, grid4, zero_smul,
    add_zero]
  ext i j
  simp only [sym_eq, Matrix.add_apply, transpose_apply, read_apply, radial, embed_eq, of_apply]
  cases i using frame_cases <;> cases j using frame_cases <;>
    simp only [row4_zero, row4_one, row4_eye, c0_eval, c1_eval, Pi.zero_apply, Angular.zero_apply,
      add_zero, zero_add, two_smul]
  all_goals first | exact add_comm .. | rfl

theorem bundle_radial (n w : Data m) :
    bundle (radial n w) = longitudinal n w := by
  simp only [bundle_eq, radial_eval, Source.pick_eval]

/-- Angular part, still to be multiplied by inverse radius. -/
def transverse : Data m →L[ℂ] Source m := bundle.comp screen

theorem bundle_gradient (s x : ℂ) (u v : Data m) :
    bundle (gradient s x u v) =
      longitudinal (nav s x u v) v + (2/x) • transverse u := by
  rw [gradient, map_add, bundle_radial, map_smul]
  rfl

def winds (u : Data m) (g : SO) := sym (read g (screen u))

theorem transverse_eq (u : Data m) : transverse u = Source.pick m (winds u) := rfl

theorem winds_eq (u : Data m) (g : SO) (a b) :
    winds u g a b =
      row4 0 0 (fun i => horiz i (embed u)) a b g +
      row4 0 0 (fun i => horiz i (embed u)) b a g := by
  rw [winds, screen_eq]
  rfl

theorem transverse_null (u : Data m) :
    (transverse u).1.1 = 0 ∧ (transverse u).1.2.1 = 0 ∧ (transverse u).2.1.2.1 = 0 := by
  rw [transverse_eq, Source.pick_apply, Source.pickSlots_apply]
  simp only [Data.pick_apply, slots, winds_eq, row4_zero, row4_one, Pi.zero_apply,
    Angular.zero_apply, add_zero]
  exact ⟨map_zero _, map_zero _, map_zero _⟩

theorem slice_winds {u : Data m} (hz : u.2.2 = 0) (g : SO) :
    sliceA (winds u g) = (u.2.1 + (2 : ℂ) • u.1) g • 1 := by
  ext i j : 2
  change winds u g (eye i) (eye j) = _
  simp only [winds_eq, row4_eye, horiz_eye, embed_eq, row4_zero, row4_one, hz, map_zero,
    zero_add, gas_ite, Angular.add_apply, Angular.smul_apply, Angular.zero_apply, c0_eval,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left e.symm, ite_eq_left e]
    ring
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), ite_eq_right e, add_zero, mul_zero]

theorem transverse_scalar {u : Data m} (hz : u.2.2 = 0) :
    (transverse u).2.1.1 = u.2.1 + (2 : ℂ) • u.1 ∧ (transverse u).2.2 = 0 := by
  rw [transverse_eq, Source.pick_apply, Source.pickSlots_apply]
  simp only [Data.pick_apply, slots_alt, slice_winds hz, trace_smul, trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_div_cancel_right₀ _ (NeZero.ne _),
    sub_self]
  exact ⟨Angular.pick_val _, map_zero _⟩

/-! ## Gauge fixing

Write P for Poisson fields in frame slots, and X for the gauge covector.
Total field has slots

  J + longitudinal(2(1-x) V, V)

where V = X', and J is the part with **no** X' (P + `load` X). Thus the
gauge conditions give V = `rate` J, and then the remaining slots of the
total field are `report` J. We work with these linear maps throughout, also
to define the seed by an explicit formula.
-/

def boost : Data m →L[ℂ] Source m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u =>
        ((0, (2:ℂ) • u.1, 0), (0, (4:ℂ) • u.2.1, (2:ℂ) • u.2.2), 0)
      map_add' := by intros; simp
      map_smul' := by
        intro a u
        simp [smul_comm _ a] }

theorem boost_eq (u : Data m) : boost u =
    ((0, (2:ℂ) • u.1, 0), (0, (4:ℂ) • u.2.1, (2:ℂ) • u.2.2), 0) := rfl

def drag : Data m →L[ℂ] Polar m := (snd ..).comp boost

def brake : Source m →L[ℂ] Data m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun J => ((-1/2 : ℂ) • J.1.1, J.2.1.1 - J.1.2.1, -J.1.2.2)
      map_add' := by intros; simp [add_sub_add_comm]; exact add_comm ..
      map_smul' := by
        intro a J
        simp [smul_comm _ a, smul_sub] }

def tilt : Source m →L[ℂ] Data m :=
  ContinuousLinearMap.prod 0 (((fst ..).comp (fst ..)).prod 0)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b c : E)

-- Vector-valued coefficient shapes; later applied to spaces of operators.

def mix (s x : ℂ) := s • a + (2/x) • b

def line (x : ℂ) := a + (1-x) • b

def quad (x : ℂ) := line a (line b c x) x

def quadPrime := -line b c 0

theorem mix_diff (x) : Differentiable ℂ (fun s => mix a b s x) :=
  (differentiable_id.fun_smul (differentiable_const _)).fun_add (differentiable_const _)

variable [NormedSpace ℝ E]

theorem mix_cd (s) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun t : ℝ => mix a b s t) x := by
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => 2/t) x :=
    contDiffAt_const.div contDiffAt_id hx.ne'
  simp_rw [mix, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div]
  exact contDiffAt_const.add
    ((Complex.ofRealCLM.contDiff.comp_contDiffAt x hr).smul contDiffAt_const)

theorem mix_deriv (s) :
    HasDerivAt (fun x : ℝ => mix a b s x) ((-8:ℂ) • b) crest := by
  have d : HasDerivAt (fun t : ℝ => 2 / (t : ℂ)) (-8:ℂ) crest := by
    have e := (hasDerivAt_const _ (2:ℂ)).div
      ((hasDerivAt_id' crest).ofReal_comp) (cne crest_mem.1)
    norm_num [crest] at e
    exact e
  unfold mix
  exact (d.smul_const _).const_add _

theorem coef_cd : ContDiff ℝ ∞ (fun x : ℝ => 1 - (x : ℂ)) :=
  contDiff_const.sub Complex.ofRealCLM.contDiff

theorem line_cd : ContDiff ℝ ∞ (fun x : ℝ => line a b x) :=
  contDiff_const.add (coef_cd.smul contDiff_const)

theorem quad_cd : ContDiff ℝ ∞ (fun x : ℝ => quad a b c x) :=
  contDiff_const.add (coef_cd.smul (line_cd b c))

theorem quad_deriv :
    HasDerivAt (fun x : ℝ => quad a b c x) (quadPrime b c) crest := by
  have p : HasDerivAt (fun x : ℝ => 1 - (x : ℂ)) (-1:ℂ) crest :=
    ((hasDerivAt_id' crest).ofReal_comp).const_sub 1
  have q : HasDerivAt (fun x : ℝ => (1 - (x : ℂ))^2) (-1:ℂ) crest := by
    convert! p.pow 2 using 1
    norm_num [crest]
  rw [quadPrime, line, sub_zero, one_smul, ← neg_one_smul ℂ, smul_add]
  simp_rw [quad, line, smul_add, smul_smul, ← sq]
  exact ((p.smul_const _).fun_add (q.smul_const _)).const_add _

end

def load (s x : ℂ) : Data m →L[ℂ] Source m := mix boost transverse s x
def rate (x : ℂ) : Source m →L[ℂ] Data m := line brake tilt x
def report (x : ℂ) : Source m →L[ℂ] Polar m :=
  quad (snd ..) (drag.comp brake) (drag.comp tilt) x
def reportPrime : Source m →L[ℂ] Polar m := quadPrime (drag.comp brake) (drag.comp tilt)

theorem block_eq (x) (J : Source m) :
    line (drag.comp brake) (drag.comp tilt) x J = drag (rate x J) := by
  simp only [line, rate, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    map_add, map_smul]

theorem reportPrime_eq (J : Source m) : reportPrime J = -drag (rate 0 J) := by
  rw [reportPrime, quadPrime, _root_.neg_apply, block_eq]

theorem load_eq (s x : ℂ) (u : Data m) :
    load s x u = s • boost u + (2/x) • transverse u := rfl

theorem drag_eq (u : Data m) :
    drag u = ((0, (4:ℂ) • u.2.1, (2:ℂ) • u.2.2), 0) := rfl

theorem tilt_eq (J : Source m) :
    tilt J = (0, J.1.1, 0) := rfl

theorem brake_eq (J : Source m) :
    brake J = ((-1/2 : ℂ) • J.1.1, J.2.1.1 - J.1.2.1, -J.1.2.2) := rfl

theorem rate_eq (x : ℂ) (J : Source m) :
    rate x J = ((-1/2 : ℂ) • J.1.1, J.2.1.1 - J.1.2.1 + (1-x) • J.1.1, -J.1.2.2) := by
  change brake J + (1-x) • tilt J = _
  simp [tilt_eq, brake_eq]

theorem report_eq (x : ℂ) (J : Source m) :
    report x J = J.2 + (1-x) • drag (rate x J) := by
  rw [report, quad, line, _root_.add_apply, _root_.smul_apply, block_eq]
  rfl

def wt (v : Data m) : Source m := (((2:ℂ) • v.1, v.2.1, v.2.2), 0)

theorem longitudinal_split (u v : Data m) :
    longitudinal ((2:ℂ) • u) v = boost u + wt v := by
  simp only [longitudinal, boost_eq, wt, Prod.smul_fst, Prod.smul_snd,
    Prod.mk_add_mk, zero_add, add_zero, smul_smul]
  norm_num

theorem regulated (x : ℂ) (J : Source m) :
    J + ((1-x) • boost (rate x J) + wt (rate x J)) = fit (report x J) := by
  apply Prod.ext
  · simp only [fit, report_eq, drag_eq, boost_eq, wt, Prod.fst_add, smul_zero,
      add_zero, rate_eq, Prod.smul_mk, Prod.mk_add_mk, zero_add, smul_smul]
    rw [show 2 * (-1/2 : ℂ) = -1 by norm_num, neg_one_smul, mul_neg_one, neg_smul,
      ← add_assoc, neg_add_cancel_comm]
    exact Prod.ext (add_neg_cancel _) (Prod.ext (add_sub_cancel ..) (add_neg_cancel _))
  · change J.2 + ((1-x) • drag (rate x J) + 0) = report x J
    rw [add_zero, report_eq]

theorem regulated_total (s x : ℂ) (H : Source m) (u : Data m) :
    let J := H + load s x u
    H + bundle (gradient s x u (rate x J)) = fit (report x J) := by
  dsimp only
  rw [bundle_gradient, nav, longitudinal_split, map_add, map_smul, map_smul, ← regulated,
    load_eq, add_assoc (s • boost u), add_right_comm (s • boost u), ← add_assoc H]

theorem rate_cd : ContDiff ℝ ∞ (fun x : ℝ => rate (m := m) x) :=
  line_cd brake tilt

theorem load_cd (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun t : ℝ => load (m := m) s t) x :=
  mix_cd boost transverse s hx

theorem load_diff (x : ℂ) :
    Differentiable ℂ (fun s => load (m := m) s x) :=
  mix_diff boost transverse x

theorem load_deriv (s : ℂ) :
    HasDerivAt (fun t : ℝ => load (m := m) s t) ((-8 : ℂ) • transverse) crest :=
  mix_deriv boost transverse s

theorem report_cd : ContDiff ℝ ∞ (fun x : ℝ => report (m := m) x) :=
  quad_cd (snd ..) (drag.comp brake) (drag.comp tilt)

theorem report_deriv :
    HasDerivAt (fun x : ℝ => report (m := m) x) reportPrime crest :=
  quad_deriv (snd ..) (drag.comp brake) (drag.comp tilt)

/-! ## The regular gauge ODE -/

def cargo (s : ℂ) (k : Kit m) (X : ℝ → Data m) (x : ℝ) : Source m :=
  bulk s x k + load s x (X x)

def answer (s : ℂ) (k : Kit m) (X : ℝ → Data m) (x : ℝ) : Polar m :=
  report x (cargo s k X x)

structure Flow (s : ℂ) (k : Kit m) (X : ℝ → Data m) : Prop where
  der : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt X (rate x (cargo s k X x)) x
  cone : Tendsto X (𝓝[<] 1) (𝓝 (X 1))

private theorem soft_ivp
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {R : ℝ → F →L[ℂ] E} {L : ℝ → E →L[ℂ] F} {b : ℝ → F} {y : F} {t : ℝ}
    (hr : ContinuousOn R (Ioc 0 1)) (hl : ContinuousOn L (Ioc 0 1))
    (hb : ∀ x ∈ Ioo 0 1, ContinuousAt b x) (hy : Tendsto b (𝓝[<] 1) (𝓝 y))
    (ht : t ∈ Ioc 0 1) (u : E) :
    ∃ X : ℝ → E, X t = u ∧
      (∀ x ∈ Ioo 0 1, HasDerivAt X (R x (b x + L x (X x))) x) ∧
      Tendsto X (𝓝[<] 1) (𝓝 (X 1)) := by
  have h : ContinuousOn (Function.update b 1 y) (Ioc 0 1) := by
    intro x hx
    rcases hx.2.lt_or_eq with hx' | rfl
    · exact (continuousWithinAt_update_of_ne hx'.ne).mpr
        (hb x ⟨hx.1,hx'⟩).continuousWithinAt
    · rwa [continuousWithinAt_update_same, Ioc_sdiff_right, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
  let A := fun x => (R x).comp (L x)
  let f := fun x => R x (Function.update b 1 y x)
  let X := Volterra.ivpOn t A u f
  have d {x} (hx : x ∈ Ioc 0 1) :
      HasDerivWithinAt X (A x (X x) + f x) (Ioc 0 1) x :=
    Volterra.ivpOn_deriv ordConnected_Ioc ht (hr.clm_comp hl) (hr.clm_apply h) u hx
  refine ⟨X, Volterra.ivpOn_start _, ?_, ?_⟩
  · intro x hx
    have e : A x (X x) + f x = R x (b x + L x (X x)) := by
      simp only [f, A, Function.update_of_ne hx.2.ne, ContinuousLinearMap.comp_apply, map_add]
      exact add_comm ..
    rw [← e]
    exact (d (Ioo_subset_Ioc_self hx)).hasDerivAt (Ioc_mem_nhds hx.1 hx.2)
  · rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact (d ⟨zero_lt_one,le_rfl⟩).continuousWithinAt.mono Ioo_subset_Ioc_self

theorem flow_exists {s} (hs : 1 ≤ Complex.re s) (k : Kit m)
    {t : ℝ} (ht : t ∈ Ioc 0 1) (u : Data m) :
    ∃ X, Flow s k X ∧ X t = u := by
  obtain ⟨X,hx,d,y⟩ := soft_ivp rate_cd.continuous.continuousOn
    (L := fun x => load s x)
    (fun _ h => (load_cd s h.1).continuousAt.continuousWithinAt)
    (fun _ h => (bulk_smooth s k h).continuousAt) (bulk_cone hs k) ht u
  exact ⟨X, ⟨d,y⟩, hx⟩

section

variable {s : ℂ} {k : Kit m} {X : ℝ → Data m}

theorem cargo_cd {x : ℝ} (hx : x ∈ Ioo 0 1)
    {n : ℕ∞ω} (hn : n ≤ ∞) (h : ContDiffAt ℝ n X x) :
    ContDiffAt ℝ n (cargo s k X) x := by
  unfold cargo
  exact ((bulk_smooth s k hx).of_le hn).add (smooth_capp ((load_cd s hx.1).of_le hn) h)

variable (h : Flow s k X)
include h

theorem Flow.smooth : ContDiffOn ℝ ∞ X (Ioo 0 1) := by
  have d : DifferentiableOn ℝ X (Ioo 0 1) :=
    fun x hx => (h.der x hx).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa using d.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨d, by simp, ?_⟩
    have cd : ContDiffOn ℝ n (fun x : ℝ => rate x (cargo s k X x)) (Ioo 0 1) := by
      intro x hx
      have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      exact (smooth_capp ((rate_cd.of_le hn).contDiffAt)
        (cargo_cd hx hn (ih.contDiffAt (isOpen_Ioo.mem_nhds hx)))).contDiffWithinAt
    exact cd.congr fun x hx => (h.der x hx).deriv

omit h in
theorem reach_inner {x} (hx : x ∈ reach) : x ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_trans (by norm_num) hx.1, hx.2⟩

theorem Flow.patch (he : error s k = 0) :
    RayPatch (s-1) (answer s k X) where
  smooth x hx :=
    smooth_capp report_cd.contDiffAt (cargo_cd (strip_inner hx) le_rfl
      (h.smooth.contDiffAt (isOpen_Ioo.mem_nhds (strip_inner hx))))
  physical := by
    have ext := Extend.build s
      (fun _ hx => h.smooth.contDiffAt (isOpen_Ioo.mem_nhds (reach_inner hx)))
    refine ⟨_, (solves_poisson s (knit k) he (knit_symm k)).add ext.solves, ?_⟩
    intro x hx g
    have i := strip_inner hx
    rw [map_add, ← bulk_eval i, ← ext.slots hx (h.der x i), ← map_add, answer, cargo]
    rw [regulated_total]

theorem Flow.endpoint (hs : 1 ≤ s.re) :
    Tendsto (answer s k X) (𝓝[<] 1) (𝓝 ((rim k + load s 1 (X 1)).2)) := by
  have L : Tendsto (fun x : ℝ => load (m := m) s x) (𝓝[<] 1) (𝓝 (load s 1)) := by
    rw [← Complex.ofReal_one]
    exact (load_cd s zero_lt_one).continuousAt.continuousWithinAt
  have R : Tendsto (fun x : ℝ => report (m := m) x) (𝓝[<] 1) (𝓝 (report 1)) := by
    rw [← Complex.ofReal_one]
    exact report_cd.continuous.continuousAt.continuousWithinAt
  have e := tendsto_capp R ((bulk_cone hs k).add (tendsto_capp L h.cone))
  rw [report_eq, sub_self, zero_smul, add_zero] at e
  exact e

end

/-! ## Holomorphic seed formula -/

theorem diff_prod
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℂ → E →L[ℂ] F} {b : ℂ → E →L[ℂ] G} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Differentiable ℂ (fun s => (a s).prod (b s)) :=
  (ContinuousLinearMap.prodL (𝕜 := ℂ) (E := E) (F := F) (G := G) ℂ).differentiable.comp
    (ha.prodMk hb)

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

def both (a : E →L[ℂ] G) (b : F →L[ℂ] G) : (E × F) →L[ℂ] G :=
  a.comp (fst ..) + b.comp (snd ..)

theorem both_eq (a : E →L[ℂ] G) (b : F →L[ℂ] G) (p) :
    both a b p = a p.1 + b p.2 := rfl

theorem diff_both {a : ℂ → E →L[ℂ] G} {b : ℂ → F →L[ℂ] G}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Differentiable ℂ (fun s => both (a s) (b s)) := by
  unfold both
  exact (ha.clm_comp (differentiable_const _)).fun_add (hb.clm_comp (differentiable_const _))

end

/-- Initial parameters: kit (feeding the Poisson field), gauge data
(setting X at crest). -/
abbrev Hold (m : ℕ) := Kit m × Data m

/-- Value of cargo at index crest. -/
def manifest (s : ℂ) : Hold m →L[ℂ] Source m :=
  both (bulk s crest) (load s crest)

def manifestPrime (s : ℂ) : Hold m →L[ℂ] Source m :=
  both (bulkPrime s) ((-8:ℂ) • transverse) +
    (load s crest).comp ((rate crest).comp (manifest s))

/-- Value and x-derivative of cargo at crest to EF state. -/
def logbook : (Source m × Source m) →L[ℂ] State m :=
  crestState.comp (((report crest).comp (fst ..)).prod
    (both reportPrime (report crest)))

def port (s : ℂ) : Hold m →L[ℂ] State m :=
  logbook.comp ((manifest s).prod (manifestPrime s))

theorem manifest_eq (s) (p : Hold m) :
    manifest s p = bulk s crest p.1 + load s crest p.2 := both_eq ..

theorem prime_eq (s) (p : Hold m) : manifestPrime s p =
    bulkPrime s p.1 + (((-8 : ℂ) • transverse) p.2 + load s crest (rate crest (manifest s p))) := by
  rw [manifestPrime, _root_.add_apply, both_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, add_assoc]

theorem logbook_eq (J J' : Source m) :
    logbook (J,J') = crestState (report crest J, reportPrime J + report crest J') := by
  rw [logbook, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    both_eq, ContinuousLinearMap.comp_apply]
  rfl

theorem port_eq (s) (p : Hold m) : port s p = logbook (manifest s p, manifestPrime s p) := rfl

theorem manifest_diff : Differentiable ℂ (manifest (m := m)) := by
  unfold manifest
  exact diff_both (bulk_diff crest_mem) (load_diff crest)

theorem prime_diff : Differentiable ℂ (manifestPrime (m := m)) := by
  unfold manifestPrime
  exact (diff_both bulkPrime_diff (differentiable_const _)).fun_add
    ((load_diff crest).clm_comp ((differentiable_const _).clm_comp manifest_diff))

theorem port_diff : Differentiable ℂ (port (m := m)) := by
  unfold port
  exact (differentiable_const _).clm_comp (diff_prod manifest_diff prime_diff)

theorem Flow.port_value {s : ℂ} {k : Kit m} {X} (h : Flow s k X) :
    stateEF (answer s k X) (-4) = port s (k, X crest) := by
  have man : manifest s (k, X crest) = cargo s k X crest := by simp only [manifest_eq, cargo]
  have d : HasDerivAt (cargo s k X) (manifestPrime s (k, X crest)) crest := by
    simp only [prime_eq, man]
    have e := (bulk_deriv s k).fun_add (deriv_capp (load_deriv s) (h.der crest crest_mem))
    exact e
  simp only [port_eq, logbook_eq, man]
  unfold answer
  exact stateEF_crest (deriv_capp report_deriv d)

/-- Gauge covector initialization at crest; conventional scalar combinations
for direct comparison of spherical modes. -/
def helm : Data m →L[ℂ] Data m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ((-1/2:ℂ) • u.1, (1/2:ℂ) • u.1 + (1/8:ℂ) • u.2.1, u.2.2)
      map_add' := by intros; simp; exact add_add_add_comm ..
      map_smul' := by intro a u; simp [smul_comm _ a] }

theorem helm_eq (u : Data m) :
    helm u = ((-1/2:ℂ) • u.1, (1/2:ℂ) • u.1 + (1/8:ℂ) • u.2.1, u.2.2) := rfl

theorem helm_onto : Function.Surjective (helm (m := m)) := by
  rintro ⟨w,n,a⟩
  refine ⟨((-2:ℂ) • w,(8:ℂ) • (w+n),a), ?_⟩
  rw [helm_eq]
  simp only [smul_smul]
  norm_num

def flag : Data m →L[ℂ] Data m :=
  if m = 0 then 0 else .id _ _

def request : Column m →L[ℂ] Polar m :=
  (flag.comp (snd ..)).prod ((snd ..).comp (fst ..))

/-- Convert column parameters: reserve the first `Data` for gauge data,
the `TF` and the second `Data` for the kit, omitting the latter for cutoff zero.
Note that for the cone data, `weave` puts in a frequency-dependent
polynomial factor (nonvanishing in the desired range). -/
def stow (s : ℂ) : Column m →L[ℂ] Hold m :=
  ((weave s).comp request).prod (helm.comp ((fst ..).comp (fst ..)))

theorem stow_eq (s) (c : Column m) :
    stow s c = (weave s (flag c.2,c.1.2), helm c.1.1) := rfl

def launch : Seed m :=
  fun z => (port (z+1)).comp (stow (z+1))

theorem launch_eq (z) (c : Column m) :
    launch z c = port (z+1) (weave (z+1) (flag c.2,c.1.2), helm c.1.1) := by
  change port (z+1) (stow _ c) = _
  rw [stow_eq]

theorem launch_diff : Differentiable ℂ (launch (m := m)) := by
  have h : Differentiable ℂ (stow (m := m)) :=
    diff_prod (weave_diff.clm_comp (differentiable_const _)) (differentiable_const _)
  exact (port_diff.clm_comp h).comp (differentiable_id.add_const 1)

theorem forward {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ (z+1).re := by simpa using hz

theorem launch_solves {z : ℂ} (hz : 0 ≤ z.re) (c : Column m) :
    ∃ M, FlatPatch z M ∧ M (-4) = launch z c := by
  rw [launch_eq]
  obtain ⟨X,h,hx⟩ := flow_exists (forward hz) (weave (z+1) (flag c.2,c.1.2))
    (Ioo_subset_Ioc_self crest_mem) (helm c.1.1)
  have p := (h.patch (weave_error ..)).flat
  rw [add_sub_cancel_right] at p
  rw [← hx]
  exact ⟨_,p,h.port_value⟩

theorem translate_rim (k : Kit m) : translate (-2) (rim k).2 = k.1 := by
  rw [rim_snd, translate_apply]
  norm_num [smul_smul]

/-! Primitive spherical relations. -/

theorem transverse_base (u : Data 0) : transverse u =
    (0,(u.2.1 + (2:ℂ) • u.1, 0, 0),0) :=
  Prod.ext (Prod.ext (transverse_null u).1
    (Prod.ext (transverse_null u).2.1 (Subsingleton.elim ..)))
    (Prod.ext (Prod.ext (transverse_scalar (Subsingleton.elim ..)).1
      (Prod.ext (transverse_null u).2.2 (Subsingleton.elim ..))) (Subsingleton.elim ..))

theorem load_base (s x) (u : Data 0) :
    load s x u =
      ((0,(s*2) • u.1, 0),
        ((2/x) • (u.2.1 + (2:ℂ) • u.1), (s*4) • u.2.1, 0), 0) := by
  rw [load_eq, transverse_base, boost_eq, Subsingleton.elim u.2.2 0]
  simp [smul_smul]

theorem translate_load_base (s) (u : Data 0) :
    translate (-2) (load s 1 u).2 =
      ((u.2.1 + (2:ℂ) • u.1, (2*s) • u.2.1, 0),0) := by
  rw [load_base, translate_apply]
  simp only [smul_zero, smul_smul,
    show (-2:ℂ)^2/8 * (s*4) = 2*s from by ring]
  norm_num

theorem terminal {s : ℂ} (hs : 1 ≤ s.re) (u : Polar m) :
    ∃ w : Polar m, ∃ a : Data m, factor s • (flag w.1,w.2) +
      translate (-2) (load s 1 a).2 = u := by
  by_cases hm : m = 0
  · subst m
    have ne : s ≠ 0 := by rintro rfl; norm_num at hs
    let n := (2*s)⁻¹ • u.1.2.1
    refine ⟨(0,0), ((1/2:ℂ) • (u.1.1 - n), n, 0), ?_⟩
    simp only [map_zero, translate_load_base]
    rw [show ((0,0) : Polar 0) = 0 from rfl, smul_zero, zero_add, smul_smul,
      show 2 * (1/2:ℂ) = 1 by norm_num, one_smul, add_sub_cancel]
    have e : (2*s) • n = u.1.2.1 :=
      smul_inv_smul₀ (mul_ne_zero (by simp) ne) _
    exact Prod.ext (Prod.ext rfl (Prod.ext e (Subsingleton.elim ..))) (Subsingleton.elim ..)
  · have ne := norm_pos_iff.mp (zero_lt_one.trans_le (factor_ge hs))
    refine ⟨(factor s)⁻¹ • u, 0, ?_⟩
    rw [flag, ite_eq_right hm, ContinuousLinearMap.id_apply, Prod.mk.eta, smul_inv_smul₀ ne,
      map_zero, Prod.snd_zero, map_zero, add_zero]

theorem launch_vacuum {z : ℂ} (hz : 0 ≤ z.re) (u : Polar m) :
    ∃ (c : Column m) (M : ℝ → State m), FlatPatch z M ∧ M (-4) = launch z c ∧
      Tendsto (fun y => (M y).1) (𝓝[<] (-2)) (𝓝 u) := by
  obtain ⟨w,a,e⟩ := terminal (forward hz) u
  obtain ⟨X,h,hx⟩ := flow_exists (forward hz) (weave (z+1) (flag w.1,w.2))
    (t := 1) ⟨zero_lt_one,le_rfl⟩ a
  obtain ⟨d,hd⟩ := helm_onto (X crest)
  have p := (h.patch (weave_error ..)).flat
  rw [add_sub_cancel_right] at p
  refine ⟨((d,w.2),w.1),_,p,?_,?_⟩
  · rw [h.port_value, launch_eq]
    simp only [hd]
  · have t := stateEF_end (h.endpoint (forward hz))
    rwa [hx, Prod.snd_add, map_add, translate_rim, weave_fst, e] at t

theorem launch_base (z) (c : Column 0) :
    launch z c = port (z+1) (0,helm c.1.1) := by
  have e : (flag c.2, c.1.2) = (0 : Polar 0) :=
    Prod.ext (by simp [flag]) (Subsingleton.elim ..)
  rw [launch_eq, e, map_zero]

theorem launch_ignores (z) (c : Column 0) : launch z c = launch z (c.1,0) := by
  rw [launch_base, launch_base]

/-! ## Calibration in spherical symmetry -/

namespace Calibration

def mono (b f v : Scalar 0) : Source 0 := ((0,b,0),(f,v,0),0)

def vals (f v : Scalar 0) : Polar 0 := ((f,v,0),0)

theorem rate_mono (x) (b f v) : rate x (mono b f v) = (0, f-b, 0) := by
  simp [rate_eq, mono]

theorem report_mono (b f v) : report crest (mono b f v) = vals f (v + (2:ℂ) • (f-b)) := by
  rw [report_eq, rate_mono, drag_eq]
  norm_num [mono, vals, crest, smul_smul]

theorem reply (b f v f' v') :
    reportPrime (mono b f v) + report crest (mono 0 f' v') =
      vals f' (-((4:ℂ) • (f-b)) + (v' + (2:ℂ) • f')) := by
  rw [report_mono, reportPrime_eq, rate_mono, drag_eq]
  simp [vals]

theorem log_mono (b f v f' v') :
    logbook (mono b f v, mono 0 f' v') =
      crestState (vals f (v + (2:ℂ) • (f-b)),
        vals f' (-((4:ℂ) • (f-b)) + (v' + (2:ℂ) • f'))) := by
  rw [logbook_eq, report_mono, reply]

theorem mono_pair (s : ℂ) (u : Data 0) :
    let t := u.2.1 + (2:ℂ) • u.1
    let f := (4:ℂ) • t
    let b := (s*2) • u.1
    let n := f-b
    port s (0,u) =
      logbook (mono b f ((s*4) • u.2.1),
        mono 0 ((-8:ℂ) • t + (4:ℂ) • n) ((s*4) • n)) := by
  intro t f b n
  have e : manifest s (0,u) = mono b f ((s*4) • u.2.1) := by
    rw [manifest_eq, load_base, show 2/(crest:ℂ) = 4 by norm_num [crest]]
    simp only [map_zero, zero_add]
    rfl
  simp only [port_eq, prime_eq, e, rate_mono, load_base,
    _root_.smul_apply, transverse_base,
    show 2/(crest:ℂ) = 4 by norm_num [crest]]
  simp only [map_zero, zero_add, smul_zero, add_zero,
    Prod.smul_mk, Prod.mk_add_mk]
  rfl

def sample (g : SO) (m : State 0) :=
  (m.1.1.1 g, m.1.1.2.1 g, m.2.1.1 g, m.2.1.2.1 g)

theorem sample_crest (g : SO) (f v f' v') :
    sample g (crestState (vals f v, vals f' v')) =
      (1/2 * f g, 2 * v g,
       1/2 * (1/8 * f' g), -(v g) + 2 * (1/8 * v' g)) := by
  rw [crestState_eq, bindState_apply, translate_apply, translateD_apply, translate_apply]
  norm_num [sample, vals]

private theorem scalar_calc (z a c : ℂ) :
    let s := z+1
    let w := (-1/2) * a
    let r := (1/2) * a + (1/8) * c
    let t := r + 2*w
    let f := 4*t
    let n := f - (s*2)*w
    let v := (s*4)*r + 2*n
    let f' := (-8)*t + 4*n
    let v' := -(4*n) + ((s*4)*n + 2*f')
    (1/2 * f, 2 * v, 1/2 * (1/8 * f'), -v + 2 * (1/8 * v')) =
    (-a + c / 4, (z+3) * c + 8*z*a, c/16 + z*a/4, -c + (z-3)*z*a) := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring

theorem sample_launch (z) (p : Column 0) (g) :
    let a := p.1.1.1 g
    let c := p.1.1.2.1 g
    sample g (launch z p) =
      (-a + c / 4, (z+3) * c + 8*z*a, c/16 + z*a/4, -c + (z-3)*z*a) := by
  rw [launch_base, mono_pair, log_mono, sample_crest, helm_eq]
  simp only [Angular.add_apply, Angular.smul_apply, Angular.sub_apply, Angular.neg_apply]
  exact scalar_calc ..

end Calibration

end

/-!
# High-frequency test on the center columns

Completion of the `CenterAPI` proof. For the estimate at high scaling
frequency we want the EF values and an outgoing combination on the
tracefree block to control everything (at y=-4). Normalize not
just the column coefficients but also all cone extension coefficients
(which involved a polynomial in frequency), and extract limits. It is
helpful to keep the two poles of the Poisson integral distinct in
this calculation: precisely a near-pole term is left by testing the
outgoing combination; everything else cancels, up to gauge terms.
-/
section

open Filter Matrix MeasureTheory Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo Aligned SOBo
sb_fix_matrix
open scoped Quick

namespace Test

variable {m : ℕ}

private theorem criterion
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (q : ℂ → E →L[ℂ] F) (L R : ℂ → E → ℝ)
    (hl : ∀ s (c : ℂ) v, L s (c • v) = ‖c‖ * L s v)
    (hr : ∀ s (c : ℂ) v, R s (c • v) = ‖c‖ * R s v)
    (h : ∀ (s : ℕ → ℂ) w, High s w →
      ∀ (v : ℕ → E) (a : E) (b : F), Tendsto v atTop (𝓝 a) →
        Tendsto (fun n => q (s n) (v n)) atTop (𝓝 b) → ‖(a, b)‖ = 1 →
        ∃ l r : ℝ, 0 < r ∧
          Tendsto (fun n => ‖(s n)⁻¹‖ * L (s n) (v n)) atTop (𝓝 l) ∧
          Tendsto (fun n => ‖(s n)⁻¹‖ * R (s n) (v n)) atTop (𝓝 r)) :
    ∃ C > (0:ℝ), ∀ z : ℂ, 0 ≤ z.re → C < ‖z‖ → ∀ v,
      L (z+1) v ≤ C * R (z+1) v := by
  by_contra! H
  let c (n : ℕ) : ℝ := n + 1
  have d (n : ℕ) : ∃ (z : ℂ) (v : E),
      1 ≤ (z+1).re ∧ c n < ‖z‖ ∧ c n * R (z+1) v < L (z+1) v ∧
      ‖(v, q (z+1) v)‖ = 1 := by
    obtain ⟨z,hz,he,v,hv⟩ := H (c n) (by dsimp [c]; positivity)
    let r := ‖(v,q (z+1) v)‖
    have rp : 0 < r := by
      apply norm_pos_iff.mpr
      intro e
      rw [show v = (0 : ℂ) • v by rw [zero_smul]; exact congr_arg Prod.fst e, hl, hr] at hv
      simp at hv
    have e : ‖(r : ℂ)⁻¹‖ = r⁻¹ := by simp [abs_of_pos rp]
    refine ⟨z, (r : ℂ)⁻¹ • v, forward hz, he, ?_, ?_⟩
    · rw [hl, hr, e, mul_left_comm]
      exact mul_lt_mul_of_pos_left hv (inv_pos.mpr rp)
    · rw [map_smul, ← Prod.smul_mk, norm_smul, e]
      exact inv_mul_cancel₀ rp.ne'
  choose z v pos he hv heq using d
  let s := fun n => z n + 1
  let X := fun n => ((v n,q (s n) (v n)), wake (s n))
  have compact : IsCompact (Metric.sphere (0 : E × F) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
    let := FiniteDimensional.proper ℂ (E × F)
    exact (isCompact_sphere ..).prod (isCompact_closedBall ..)
  obtain ⟨⟨⟨a,b⟩,w⟩,m,φ,hφ,t⟩ := compact.tendsto_subseq (x := X) (fun n =>
    ⟨mem_sphere_zero_iff_norm.mpr (heq n), mem_closedBall_zero_iff.mpr (wake_le (pos n))⟩)
  have ct : Tendsto c atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have zt := tendsto_atTop_mono (fun n => (he n).le) ct
  have hi : High (s ∘ φ) w :=
    ⟨fun n => pos _, (large_plus zt).comp hφ.tendsto_atTop, t.snd_nhds⟩
  obtain ⟨l,r,p,Lt,Rt⟩ := h _ _ hi (v ∘ φ) a b t.fst_nhds.fst_nhds t.fst_nhds.snd_nhds
    (mem_sphere_zero_iff_norm.mp m.1)
  have u := (ct.comp hφ.tendsto_atTop).atTop_mul_pos p Rt
  obtain ⟨n,hn,hn'⟩ := ((Lt.eventually (gt_mem_nhds (lt_add_one l))).and
    (u.eventually (eventually_ge_atTop (l+1)))).exists
  have e := hn.trans_le hn'
  rw [mul_left_comm ((c ∘ φ) n)] at e
  exact e.not_ge (mul_le_mul_of_nonneg_left (hv (φ n)).le (norm_nonneg _))

/-! ## Limits of slot coefficients -/

theorem load_half (s) (u : Data m) :
    load s crest u = s • boost u + (4:ℂ) • transverse u := by
  rw [load_eq, show 2 / (crest : ℂ) = 4 by norm_num [crest]]

def rest (s : ℂ) (p : Hold m) := bulk s crest p.1 + (4:ℂ) • transverse p.2

def rests (w : ℂ) (b : Hold m) := haze w b.1 + (4:ℂ) • transverse b.2

theorem man_eq (s) (p : Hold m) : manifest s p = rest s p + s • boost p.2 := by
  rw [manifest_eq, load_half, rest, add_assoc, add_comm (s • _)]

def ef : Source m →L[ℂ] Polar m := (translate (-4)).comp (report crest)

theorem ef_eq (J : Source m) : ef J = translate (-4) (report crest J) := rfl

theorem port_ef (s) (p : Hold m) : (port s p).1 = ef (manifest s p) := by
  rw [port_eq, logbook_eq, crestState_eq, bindState_apply]
  rfl

theorem low (s) (p : Hold m) :
    (port s p).1.1.1 = (1/2:ℂ) • (rest s p).2.1.1 ∧
    (port s p).1.2 = (rest s p).2.2 := by
  simp only [port_ef, man_eq, ef_eq, translate_apply, report_eq, drag_eq, boost_eq]
  simp

theorem report_tail (x) (J : Source m) : (report x J).2 = J.2.2 := by
  simp [report_eq, drag_eq]

theorem reply_tail (J K : Source m) : (reportPrime J + report crest K).2 = K.2.2 := by
  simp [report_tail, reportPrime_eq, drag_eq]

theorem crest_tail (u v : Polar m) :
    (crestState (u,v)).2.2 = (1/8:ℂ) • v.2 + (1/4:ℂ) • u.2 := by
  simp only [crestState_eq, bindState_apply, translate_apply, translateD_apply,
    Prod.snd_add, Prod.smul_snd, zero_add]

theorem log_d (J K : Source m) :
    (logbook (J,K)).2.2 = (1/8:ℂ) • K.2.2 + (1/4:ℂ) • J.2.2 := by
  simp only [logbook_eq, crest_tail, reply_tail, report_tail]

theorem port_d (s) (p : Hold m) :
    (port s p).2.2 = (1/8:ℂ) • (manifestPrime s p).2.2 + (1/4:ℂ) • (rest s p).2.2 := by
  rw [port_eq, log_d, man_eq]
  simp [boost_eq]

def wave (w : ℂ) (b : Hold m) := ((2:ℂ) • rim b.1 - haze w b.1).2.2

section

variable {s : ℕ → ℂ} {w : ℂ} {p : ℕ → Hold m} {b : Hold m}
  (h : High s w) (hp : Tendsto p atTop (𝓝 b))
include h hp

theorem rest_limit : Tendsto (fun n => rest (s n) (p n)) atTop (𝓝 (rests w b)) :=
  (bulk_high h hp.fst_nhds).add
    ((transverse.continuous.continuousAt.tendsto.comp hp.snd_nhds).const_smul (4:ℂ))

theorem man_limit :
    Tendsto (fun n => (s n)⁻¹ • manifest (s n) (p n)) atTop (𝓝 (boost b.2)) := by
  have t := (h.inv.smul (rest_limit h hp)).add
    (boost.continuous.continuousAt.tendsto.comp hp.snd_nhds)
  rw [zero_smul, zero_add] at t
  simp only [man_eq, smul_add, inv_smul_smul₀ (h.ne _)]
  exact t

theorem ef_limit :
    Tendsto (fun n => (s n)⁻¹ • (port (s n) (p n)).1) atTop (𝓝 (ef (boost b.2))) := by
  simp only [port_ef, ← map_smul ef]
  exact ef.continuous.continuousAt.tendsto.comp (man_limit h hp)

theorem drag_limit :
    Tendsto (fun n =>
      (s n)⁻¹ • (transverse (rate crest (manifest (s n) (p n)))).2.2) atTop (𝓝 0) := by
  have e : (rate crest (boost b.2)).2.2 = 0 := by simp [rate_eq, boost_eq]
  rw [← (transverse_scalar e).2]
  refine (transverse.continuous.continuousAt.tendsto.comp
    ((rate crest).continuous.continuousAt.tendsto.comp (man_limit h hp))).snd_nhds.snd_nhds.congr ?_
  intro n
  simp only [Function.comp_apply, map_smul, Prod.smul_snd]

theorem prime_limit :
    Tendsto (fun n => (1/2:ℂ) • ((s n)⁻¹ • (manifestPrime (s n) (p n)).2.2))
      atTop (𝓝 (wave w b)) := by
  have t := h.inv.smul
    (transverse.continuous.continuousAt.tendsto.comp hp.snd_nhds).snd_nhds.snd_nhds
  have td := ((t.const_smul (-8:ℂ)).add
    ((drag_limit h hp).const_smul (4:ℂ))).const_smul (1/2:ℂ)
  rw [zero_smul, smul_zero, smul_zero, zero_add, smul_zero] at td
  have u := (bulkPrime_high h hp.fst_nhds).snd_nhds.snd_nhds.add td
  rw [add_zero] at u
  refine u.congr ?_
  intro n
  rw [prime_eq, load_half]
  simp only [Function.comp_apply, boost_eq, Prod.smul_snd,
    Prod.snd_add, smul_zero, zero_add, _root_.smul_apply,
    ← smul_add, smul_comm (-8:ℂ) (s n)⁻¹, smul_comm (4:ℂ) (s n)⁻¹]

theorem d_limit :
    Tendsto (fun n => (s n)⁻¹ • (port (s n) (p n)).2.2) atTop (𝓝 ((1/4:ℂ) • wave w b)) := by
  have t := ((prime_limit h hp).add
    (h.inv.smul (rest_limit h hp).snd_nhds.snd_nhds)).const_smul (1/4:ℂ)
  rw [zero_smul, add_zero] at t
  refine t.congr ?_
  intro n
  rw [port_d, smul_comm (1/2:ℂ), ← smul_add, smul_comm, smul_add (1/4:ℂ), smul_smul (1/4:ℂ)]
  norm_num

end

/-! ## The costs and their limits -/

def castoff (s : ℂ) : Polar m →L[ℂ] Hold m :=
  (stow s).comp (ContinuousLinearMap.inl ..)

theorem castoff_eq (s) (v : Polar m) :
    castoff s v = (weave s (0,v.2), helm v.1) := by
  change stow s (v,0) = _
  simp only [stow_eq, map_zero]

def left (s : ℂ) (v : Polar m) :=
  ‖s-1‖ * ‖v‖ + ‖(port s (castoff s v)).2.2‖

def right (s : ℂ) (v : Polar m) :=
  let M := port s (castoff s v)
  ‖M.1‖ + ‖s-1‖ * ‖M.1.1.1‖ + ‖(s-1) • M.1.2 + (4:ℂ) • M.2.2‖

theorem left_smul (s c : ℂ) (v : Polar m) : left s (c • v) = ‖c‖ * left s v := by
  simp [left, norm_smul, mul_add, mul_left_comm _ ‖c‖]

theorem right_smul (s c : ℂ) (v : Polar m) : right s (c • v) = ‖c‖ * right s v := by
  simp [right, norm_smul, mul_add, mul_left_comm _ ‖c‖, smul_comm _ c, ← smul_add]

/-- Limiting outgoing test. -/
def north (b : Hold m) := (2:ℂ) • b.1.1.2 + (4:ℂ) • (transverse b.2).2.2

def price (w : ℂ) (b : Hold m) :=
  ‖ef (boost b.2)‖ + ‖(1/2:ℂ) • (rests w b).2.1.1‖ + ‖north b‖

theorem north_eq (w : ℂ) (b : Hold m) :
    (rests w b).2.2 + (4:ℂ) • ((1/4:ℂ) • wave w b) = north b := by
  rw [smul_smul, show 4 * (1/4:ℂ) = 1 by norm_num, one_smul]
  simp only [rests, wave, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, rim_snd, north]
  rw [add_right_comm, add_sub_cancel]

theorem ef_boost (u : Data m) :
    ef (boost u) =
      ((0, (8:ℂ) • (u.2.1 - u.1), (-4:ℂ) • u.2.2), 0) := by
  rw [ef_eq, translate_apply, report_eq, drag_eq, rate_eq, boost_eq]
  norm_num [crest, smul_smul, sub_eq_add_neg]

theorem zero_price {w : ℂ} {b : Hold m}
    (h : price w b ≤ 0) (hs : b.1.1.1 = 0) (ht : b.1.2 = 0) : b = 0 := by
  have z : price w b = 0 := le_antisymm h (by unfold price; positivity)
  rw [price, add_eq_zero_iff_of_nonneg (by positivity) (norm_nonneg _),
    add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),
    norm_eq_zero, norm_eq_zero, norm_eq_zero, ef_boost] at z
  obtain ⟨⟨p,q⟩,r⟩ := z
  simp at p
  obtain ⟨f,g⟩ := transverse_scalar p.2
  simp [north, g] at r
  have k : b.1 = 0 := Prod.ext (Prod.ext hs r) ht
  have e := sub_eq_zero.mp p.1
  have f' : (transverse b.2).2.1.1 = (3:ℂ) • b.2.1 := by
    rw [f, e, show (3:ℂ) = 1+2 by norm_num, add_smul, one_smul]
  simp [rests, k, haze_zero, f'] at q
  exact Prod.ext k (Prod.ext q (Prod.ext (e.trans q) p.2))

section

variable {s : ℕ → ℂ} {w : ℂ} (h : High s w)
include h

theorem ratio : Tendsto (fun n => (s n)⁻¹ * (s n - 1)) atTop (𝓝 1) := by
  simp only [mul_sub, inv_mul_cancel₀ (h.ne _), mul_one]
  simpa using! h.inv.const_sub 1

variable {v : ℕ → Polar m} {a : Polar m} {b : Hold m}
  (hp : Tendsto (fun n => castoff (s n) (v n)) atTop (𝓝 b))
include hp

theorem left_limit (hv : Tendsto v atTop (𝓝 a)) :
    ∃ l, Tendsto (fun n => ‖(s n)⁻¹‖ * left (s n) (v n)) atTop (𝓝 l) := by
  refine ⟨_, (((ratio h).norm.mul hv.norm).add (d_limit h hp).norm).congr ?_⟩
  intro n
  rw [norm_mul, norm_smul, mul_assoc, ← mul_add]
  rfl

theorem right_limit :
    Tendsto (fun n => ‖(s n)⁻¹‖ * right (s n) (v n)) atTop (𝓝 (price w b)) := by
  have lo := (rest_limit h hp).snd_nhds
  have t := ((ratio h).smul lo.snd_nhds).add ((d_limit h hp).const_smul (4:ℂ))
  rw [one_smul, north_eq] at t
  have f := (ratio h).norm.mul (lo.fst_nhds.fst_nhds.const_smul (1/2:ℂ)).norm
  rw [norm_one, one_mul] at f
  unfold price
  refine (((ef_limit h hp).norm.add f).add t.norm).congr ?_
  intro n
  simp only [right, (low _ _).1, (low _ _).2, norm_smul, norm_mul, mul_add, mul_assoc]
  rw [← smul_smul, smul_comm (4:ℂ) (s n)⁻¹, ← smul_add, norm_smul]

theorem eliminated (hprice : price w b ≤ 0) : b = 0 := by
  have r n : (castoff (s n) (v n)).1.1.1 = 0 := by simp [castoff_eq, weave_fst]
  refine zero_price hprice ?_ (high_kit h.ne h.inv r ?_ hp.fst_nhds)
  · exact tendsto_nhds_unique hp.fst_nhds.fst_nhds.fst_nhds
      (tendsto_const_nhds.congr fun n => (r n).symm)
  · intro n
    rw [castoff_eq]
    exact weave_error ..

theorem positive (hv : Tendsto v atTop (𝓝 a)) (hab : ‖(a,b)‖ = 1) : 0 < price w b := by
  by_contra! c
  have e := eliminated h hp c
  subst b
  simp only [castoff_eq] at hp
  have f : helm a.1 = 0 :=
    tendsto_nhds_unique (helm.continuous.continuousAt.tendsto.comp hv.fst_nhds) hp.snd_nhds
  have f' : a.1 = 0 :=
    (LinearMap.injective_iff_surjective (f := helm.toLinearMap)).mpr helm_onto
      (f.trans (map_zero helm).symm)
  have g := le_of_tendsto_of_tendsto' hv.snd_nhds.norm hp.fst_nhds.fst_nhds.snd_nhds.norm (fun n => by
    simp only [weave_fst, Prod.smul_snd, norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) (factor_ge (h.pos n)))
  simp at g
  have ea : a = 0 := Prod.ext f' g
  simp [ea] at hab

end

theorem success :
    ∃ C > (0:ℝ), ∀ z : ℂ, 0 ≤ z.re → C < ‖z‖ → ∀ v : Polar m,
      left (z+1) v ≤ C * right (z+1) v := by
  apply criterion castoff left right left_smul right_smul
  intro s w h v a b hv hp hab
  obtain ⟨l,hl⟩ := left_limit h hp hv
  exact ⟨_,_,positive h hp hv hab,hl,right_limit h hp⟩

end Test

variable {m : ℕ}

theorem via_castoff (z) (v : Polar m) :
    launch z (v,0) = port (z+1) (Test.castoff (z+1) v) := rfl

theorem seeds : Seeds m launch where
  entire := launch_diff
  solves _ := launch_solves
  vacuum _ := launch_vacuum
  high := by
    obtain ⟨C,p,h⟩ := Test.success (m := m)
    refine ⟨C,p,?_⟩
    intro z hz hC V
    simpa only [via_castoff, Test.left, Test.right, add_sub_cancel_right] using h z hz hC V
  ignores := by rintro rfl; exact launch_ignores
  gauge := by
    rintro rfl z V g
    have e := Calibration.sample_launch z V g
    dsimp only [Calibration.sample] at e
    simpa only [Prod.mk.injEq] using e

theorem centerReady : CenterAPI := ⟨fun _ => ⟨_,seeds⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Polaris.centerReady

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris
