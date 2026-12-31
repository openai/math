module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylSplit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weyl coordinates

We normalize a triple of metrics on the meridian, including
two reference runs (Schwarzschild, Kerr). The metric is kept in
a frame with **unit-coordinate** azimuth (i.e. (1/p) ∂φ).

Here we pass to Weyl coordinates in a suitable uniform region:
build the signed area coordinate and conjugate, estimate in
all rescalings and on both secants, compare to the explicit
charts for the Kerr references. We then establish `Season.prism`,
producing potentials with decay in these coordinates, and
`Season.painting`, keeping track of the coordinate change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ultra
open scoped _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open _root_.Filter Topology
open scoped FastInstances.Normed

open Orbit Drum Mer Egg EE.Spot Cal
open scoped Matrix

abbrev Block := Mat 2 2
abbrev Quad := Mat 4 4
abbrev Mantle := P → Quad

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {e : E}

section CD

lemma cd_two {a b c d : E → ℝ}
    (ha : ContDiffAt ℝ k a e) (hb : ContDiffAt ℝ k b e)
    (hc : ContDiffAt ℝ k c e) (hd : ContDiffAt ℝ k d e) :
    ContDiffAt ℝ k (fun x => !![a x, b x; c x, d x]) e := by
  apply contDiffAt_matrix.mpr
  intro i j; fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

lemma cd_double {a b : E → Block}
    (ha : ContDiffAt ℝ k a e) (hb : ContDiffAt ℝ k b e) :
    ContDiffAt ℝ k (fun x => double (a x) (b x)) e := by
  apply contDiffAt_matrix.mpr
  intro i j; cases i using cases4 <;> cases j using cases4 <;>
    simp only [double, block, Matrix.of_apply, combine_fib, combine_bas]
  · exact ha.matrix_elem _ _
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hb.matrix_elem _ _

lemma cd_panel {t : E → ℝ} {f : E → P} (ht : ContDiffAt ℝ k t e) (hf : ContDiffAt ℝ k f e) :
    ContDiffAt ℝ k (fun x => panel (t x) (f x)) e :=
  contDiffAt_const.add ((ht.sub contDiffAt_const).smul
    ((contDiffAt_matrix (A := fun x => Matrix.vecMulVec (f x) (f x))).mpr fun i j =>
      (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hf j)))

variable {m : E → Quad}

lemma cd_gram (hm : ContDiffAt ℝ k m e) :
    ContDiffAt ℝ k (fun x => gram (m x)) e :=
  contDiffAt_matrix.mpr fun _ _ => hm.matrix_elem _ _

lemma cd_mixed (hm : ContDiffAt ℝ k m e) :
    ContDiffAt ℝ k (fun x => mixed (m x)) e :=
  contDiffAt_matrix.mpr fun _ _ => hm.matrix_elem _ _

lemma cd_base (hm : ContDiffAt ℝ k m e) (hd : (gram (m e)).det ≠ 0) :
    ContDiffAt ℝ k (fun x => base (m x)) e :=
  (contDiffAt_matrix.mpr fun _ _ => hm.matrix_elem _ _).sub
    ((cd_mixed hm).matrix_transpose.matrix_mul
      (((cd_gram hm).matrix_inv hd).matrix_mul (cd_mixed hm)))

lemma cd_split (hm : ContDiffAt ℝ k m e) (hd : (gram (m e)).det ≠ 0) :
    ContDiffAt ℝ k (fun x => splitForm (m x)) e :=
  cd_double (cd_gram hm) (cd_base hm hd)

lemma cd_rt {f : E → ℝ} (hf : ContDiffAt ℝ k f e) (hd : f e ≠ 0) :
    ContDiffAt ℝ k (fun x => rt (f x)) e :=
  have ha : ContDiffAt ℝ k (fun x => |f x|) e := by
    simp_rw [← Real.sqrt_sq_eq_abs]
    exact (hf.pow _).sqrt (pow_ne_zero _ hd)
  ha.sqrt (abs_ne_zero.mpr hd)

lemma cd_area (hm : ContDiffAt ℝ k m e) (hd : (gram (m e)).det ≠ 0) :
    ContDiffAt ℝ k (fun x => area (m x)) e :=
  cd_rt (cd_gram hm).matrix_det hd

lemma cd_measure (hm : ContDiffAt ℝ k m e) (h : Firm (m e)) :
    ContDiffAt ℝ k (fun x => measureB (m x)) e :=
  cd_rt (cd_base hm h.gram_neg.ne).matrix_det h.base_pos.ne'

end CD

/-! ### Reference meridian formula -/

namespace Yolk

/-- Ratio of Kerr Σ to radius squared, with h = spin/r. -/
def sig (h : ℝ) (n : P) := 1 + h^2 * (n 1)^2

/-- Fiber block for Kerr with u = M/r. -/
def shell (u h : ℝ) (n : P) : Block :=
  let q := 2*u / sig h n
  !![-1 + q, -q*h*n 0; -q*h*n 0, 1 + h^2 + q*h^2*(n 0)^2]

def seed (u h : ℝ) (n : P) : Quad :=
  double (shell u h n) (sig h n • panel (delta u (h^2))⁻¹ n)

def raw (M a : ℝ) (x : P) :=
  seed (M*(rad x)⁻¹) (a*(rad x)⁻¹) (dir x)

variable {u h M a : ℝ} {n x : P}

lemma sig_ge (h n) : 1 ≤ sig h n := le_add_of_nonneg_right (by positivity)
lemma sig_pos (h n) : 0 < sig h n := one_pos.trans_le (sig_ge _ _)

lemma cd_seed {U H : E → ℝ} {N : E → P}
    (hu : ContDiffAt ℝ k U e) (hh : ContDiffAt ℝ k H e) (hn : ContDiffAt ℝ k N e)
    (hp : 0 < delta (U e) ((H e)^2)) :
    ContDiffAt ℝ k (fun x => seed (U x) (H x) (N x)) e := by
  have hz := contDiffAt_pi.mp hn
  have hs : ContDiffAt ℝ k (fun x => sig (H x) (N x)) e :=
    contDiffAt_const.add ((hh.pow _).mul ((hz 1).pow _))
  have h2 := (contDiffAt_const (c := (2:ℝ))).mul hu
  have hd : ContDiffAt ℝ k (fun x => delta (U x) ((H x)^2)) e :=
    (contDiffAt_const.sub h2).add (hh.pow _)
  have hq := h2.div hs (sig_pos _ _).ne'
  have ha := (hq.neg.mul hh).mul (hz 0)
  exact cd_double
    (cd_two (contDiffAt_const.add hq) ha ha
      ((contDiffAt_const.add (hh.pow 2)).add ((hq.mul (hh.pow 2)).mul ((hz 0).pow 2))))
    (hs.smul (cd_panel (hd.inv hp.ne') hn))

lemma good (hu : 2*u < 1) (h) : Good u (h^2) :=
  ⟨add_pos_of_pos_of_nonneg (sub_pos.mpr hu) (sq_nonneg _), by linarith⟩

lemma small (hx : 0 < rad x) (hr : 2*M < rad x) : 2 * (M * (rad x)⁻¹) < 1 := by
  simpa only [mul_inv_cancel₀ hx.ne', mul_assoc] using
    mul_lt_mul_of_pos_right hr (inv_pos.mpr hx)

lemma cd_raw {U H : E → ℝ} {N : E → P}
    (hu : ContDiffAt ℝ k U e) (hh : ContDiffAt ℝ k H e) (hn : ContDiffAt ℝ k N e)
    (hx : 0 < rad (N e)) (hr : 2*U e < rad (N e)) :
    ContDiffAt ℝ k (fun x => raw (U x) (H x) (N x)) e :=
  have ne := rad_pos_iff.mp hx
  have hs := ((contDiffAt_rad ne).comp e hn).inv hx.ne'
  cd_seed (hu.mul hs) (hh.mul hs) ((contDiffAt_dir ne).comp e hn) (good (small hx hr) _).pos

lemma raw_scale (M a x) {s : ℝ} (hs : 0 < s) :
    raw M a (s⁻¹ • x) = raw (M*s) (a*s) x := by
  rw [raw, rad_smul, abs_of_pos (inv_pos.mpr hs), mul_inv, inv_inv,
    dir_smul (inv_pos.mpr hs), ← mul_assoc M, ← mul_assoc a, raw]

lemma gram_seed (u h n) : gram (seed u h n) = shell u h n := gram_double ..
lemma base_seed (u h n) : base (seed u h n) = sig h n • panel (delta u (h^2))⁻¹ n :=
  base_double ..

lemma shell_det (u h) (hn : rad n = 1) :
    (shell u h n).det = -delta u (h^2) := by
  simp only [shell, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have e : (2*u / sig h n) * (1+h^2*(n 1)^2) = 2*u :=
    div_mul_cancel₀ _ (sig_pos _ _).ne'
  have en := rad_sq' n
  rw [hn] at en
  unfold delta
  -- residual q*sigma-2u + q*h²*(1-n₀²-n₁²)
  linear_combination e + (2*u / sig h n)*h^2 * en

lemma firm_seed (hu : 2*u < 1) (h) (hn : rad n = 1) : Firm (seed u h n) where
  symm := by
    refine double_symm ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp [Matrix.IsSymm, panel]
  tt := by
    change -1 + 2*u / sig h n < 0
    have : 2*u / sig h n < 1 := (div_lt_one (sig_pos _ _)).mpr (hu.trans_le (sig_ge _ _))
    linarith
  gram_neg := by
    rw [gram_seed, shell_det _ _ hn]
    exact neg_neg_of_pos (good hu h).pos
  base_pos := by
    rw [base_seed, Matrix.det_smul, panel_det _ hn]
    exact mul_pos (pow_pos (sig_pos _ _) _) (inv_pos.mpr (good hu h).pos)
  ss := by
    rw [base_seed, Matrix.smul_apply, smul_eq_mul]
    refine mul_pos (sig_pos _ _) ?_
    rw [panel, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    by_cases hz : n 1 = 0
    · simp [hz]
    have h₁ := mul_pos (inv_pos.mpr (good hu h).pos) (sq_pos_of_ne_zero hz)
    have e := rad_sq' n
    rw [hn] at e
    linarith [sq_nonneg (n 0)]

lemma firm_raw (hx : 0 < rad x) (hr : 2*M < rad x) (a) : Firm (raw M a x) :=
  firm_seed (small hx hr) _ (rad_dir (rad_pos_iff.mp hx))

lemma area_seed (hu : 2*u < 1) (h) (hn : rad n = 1) :
    area (seed u h n) = l u (h^2) := by
  rw [area, gram_seed, shell_det _ _ hn, rt_neg]
  change √|_| = _
  rw [abs_of_pos (good hu h).pos, l]

lemma area_raw (hx : 0 < rad x) (hr : 2*M < rad x) (a) :
    area (raw M a x) = l (M*(rad x)⁻¹) (a^2*((rad x)⁻¹)^2) := by
  rw [raw, area_seed (small hx hr) _ (rad_dir (rad_pos_iff.mp hx)), mul_pow]

end Yolk

namespace Drum.Firm

variable {T : Quad}

lemma rotate_eq (T : Quad) (v : P) :
    rotate T v = measureB T • J ((base T)⁻¹ *ᵥ v) := by
  ext i; fin_cases i <;> rfl

variable (h : Firm T)
include h

lemma measure_pos : 0 < measureB T :=
  rt_pos h.base_pos.ne'

lemma measure_sq : (measureB T)^2 = (base T).det :=
  (rt_sq _).trans (abs_of_pos h.base_pos)

lemma conjugate (v w : P) :
    rotate T v = w ↔ measureB T • v = (base T) *ᵥ (-J w) := by
  rw [rotate_eq]
  constructor
  · rintro rfl
    rw [map_smul, JJ, smul_neg, neg_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h.base_pos.ne'.isUnit, Matrix.one_mulVec]
  · intro e
    rw [← map_smul, ← Matrix.mulVec_smul, e, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ h.base_pos.ne'.isUnit, Matrix.one_mulVec, map_neg, JJ, neg_neg]

lemma rotate_measured (v : P) :
    measureB T • rotate T v = (base T) *ᵥ J v := by
  rw [rotate_eq, smul_smul, ← sq, h.measure_sq, ← map_smul, Matrix.inv_def,
    Ring.inverse_eq_inv, Matrix.smul_mulVec, smul_inv_smul₀ h.base_pos.ne',
    Matrix.adjugate_fin_two]
  ext i; fin_cases i <;> simp [J_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    h.base_symm.apply 0 1, add_comm]

omit h in
private lemma first (a b : Block) (i) :
    (b * a.adjugate) i 0 = (b *ᵥ (-J (a 1))) i := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, J_eq, add_comm]

omit h in
private lemma second (a b : Block) (i) :
    (b * a.adjugate) i 1 = (b *ᵥ J (a 0)) i := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, J_eq]

lemma conformal (a : Block) (he : rotate T (a 0) = a 1) :
    measureB T • (aᵀ * a) = a.det • base T := by
  have e : measureB T • aᵀ = base T * a.adjugate := by
    ext i j
    fin_cases j
    · exact (congrFun ((h.conjugate _ _).mp he) i).trans (first _ _ _).symm
    · have e := h.rotate_measured (a 0); rw [he] at e
      exact (congrFun e i).trans (second _ _ _).symm
  rw [← smul_mul_assoc, e, mul_assoc, Matrix.adjugate_mul, mul_smul_comm, mul_one]

lemma of_conformal (a : Block) (ha : a.det ≠ 0)
    (he : measureB T • (aᵀ * a) = a.det • base T) :
    rotate T (a 0) = a 1 := by
  have e : measureB T • aᵀ = base T * a.adjugate := by
    refine smul_right_injective _ ha ?_
    dsimp only
    rw [← smul_mul_assoc _ (base T), ← he, smul_mul_assoc, mul_assoc,
      Matrix.mul_adjugate, mul_smul_comm, mul_one, smul_comm]
  rw [h.conjugate]
  ext i
  rw [← first, ← e]; rfl

end Drum.Firm

namespace Yolk

variable {u M : ℝ} {n x : P}

lemma measure_seed (hu : 2*u < 1) (h) (hn : rad n = 1) :
    measureB (seed u h n) = sig h n / l u (h^2) := by
  have hf := firm_seed hu h hn
  have hg := good hu h
  refine (sq_eq_sq₀ hf.measure_pos.le (div_pos (sig_pos _ _) hg.l_pos).le).mp ?_
  rw [hf.measure_sq, base_seed, Matrix.det_smul, panel_det _ hn, div_pow, hg.l_sq,
    div_eq_mul_inv, Fintype.card_fin]

lemma conjugate_seed (hu : 2*u < 1) (h) (hn : rad n = 1) :
    rotate (seed u h n) (Egg.jac u (h^2) n 0) = Egg.jac u (h^2) n 1 := by
  have hg := good hu h
  refine (firm_seed hu h hn).of_conformal _ (hg.det_pos hn).ne' ?_
  rw [measure_seed hu h hn, hg.jac_sq hn, jac_det hn, base_seed, smul_smul, smul_smul]
  congr 1; ring

lemma conjugate_ob (hx : 0 < rad x) (hr : 2*M < rad x) (a) :
    rotate (raw M a x) (jacmat (ob M (a^2)) x 0) = jacmat (ob M (a^2)) x 1 := by
  have hf : Egg.Safe M (a^2) x := ⟨hx, good_of (sq_nonneg _) hx hr⟩
  rw [hf.jac_eq, raw, ← mul_pow]
  exact conjugate_seed (small hx hr) _ (rad_dir (rad_pos_iff.mp hx))

end Yolk

lemma cd_rotate {m : E → Quad} {v : E → P}
    (hm : ContDiffAt ℝ k m e) (h : Firm (m e))
    (hv : ContDiffAt ℝ k v e) :
    ContDiffAt ℝ k (fun x => rotate (m x) (v x)) e := by
  simp only [Firm.rotate_eq]
  exact (cd_measure hm h).smul (J.contDiff.contDiffAt.comp _
    (((cd_base hm h.gram_neg.ne).matrix_inv h.base_pos.ne').matrix_mulVec hv))

def gradient (f : P → ℝ) (x : P) : P := fun i => pd i f x

lemma gradient_dot (f : P → ℝ) (x v) : gradient f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [fderiv_apply_eq_sum_pd, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm (pd i f x) (v i)

def gradientCL : (P →L[ℝ] ℝ) →L[ℝ] P :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))

lemma Swell.gradient {r : ℝ} {c : Warp} {f : Hy (Run → P → ℝ)} (h : Swell r c f) :
    Static r c (fun i => gradient (f i)) :=
  fun S a ha => (h.der S a ha).map gradientCL gradientCL.contDiff

namespace Drum.Flip

variable (f : Flip ℝ)

lemma run_smul (c : ℝ) (x) : f.run (c • x) = c • f.run x := by
  rw [← plate_vec, Matrix.mulVec_smul, plate_vec]

def cl : P →L[ℝ] P := matCL 2 2 f.plate

lemma cl_run : (f.cl : P → P) = f.run := funext f.plate_vec

lemma cd : ContDiff ℝ ω f.run := f.cl_run ▸ f.cl.contDiff

lemma der (x) : fderiv ℝ f.run x = f.cl := by rw [← f.cl_run, f.cl.fderiv]
lemma jac (x) : jacmat f.run x = f.plate :=
  (matCL _ _).injective ((matCL_jacmat _ _).trans (f.der x))

lemma run_neg (x) : f.run (-x) = -f.run x := by rw [← f.cl_run, map_neg]

lemma run_dot (x v) : x ⬝ᵥ f.run v = f.run x ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two, run_p, run_z]; ring

variable {x : P}

lemma gradient_run {g : P → ℝ} {c : ℝ} (h : DifferentiableAt ℝ g (f.run x))
    (he : (fun z => g (f.run z)) =ᶠ[𝓝 x] (c • g)) :
    gradient g (f.run x) = c • f.run (gradient g x) := by
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_smul_field,
    fderiv_fun_comp x h (f.cd.differentiable (by simp) x), f.der] at e
  have aux (v) := DFunLike.congr_fun e (f.run v)
  ext i
  have a := aux (Pi.single i 1)
  rw [ContinuousLinearMap.comp_apply, cl_run, run_sq, Pi.smul_apply,
    smul_apply, ← gradient_dot g x, run_dot, dotProduct_single, mul_one] at a
  exact a

lemma jac_run {g : P → P} (hx : DifferentiableAt ℝ g x)
    (h : DifferentiableAt ℝ g (f.run x))
    (he : (g ∘ f.run) =ᶠ[𝓝 x] (f.run ∘ g)) :
    jacmat g (f.run x) = f.plate * jacmat g x * f.plate := by
  have hd := f.cd.differentiable (by simp)
  have e := he.jacmat_eq
  rw [jacmat_comp h (hd _), jacmat_comp (hd _) hx, jac, jac] at e
  rw [← e, mul_assoc, plate_sq, mul_one]

lemma measure_action (T : Quad) : measureB (EE.pull f.robe T) = measureB T := by
  rw [measureB, measureB, f.base_action, pull_det', plate_det, f.spread, one_mul]

lemma rotate_action (T : Quad) (v) :
    rotate (EE.pull f.robe T) (f.p • f.run v) = f.z • f.run (rotate T v) := by
  have e (x) : J (f.p • f.run x) = f.z • f.run (J x) := by
    ext i; fin_cases i <;> simp [J_eq]
    · ring
    · rw [← mul_assoc, f.p2, ← mul_assoc, f.z2]
  rw [Firm.rotate_eq, Firm.rotate_eq, f.measure_action, f.base_action, EE.pull, plate_transpose,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv f.plate_sq,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, f.plate_vec,
    f.plate_vec, run_sq, e, run_smul, smul_comm]

lemma arch_run {A : P → P} {c : ℝ} (hc : c*c = 1)
    (hd : ∀ y, rad y = rad x → ContDiffAt ℝ 1 A y ∧ closed A y)
    (ha : ∀ y, rad y = rad x → A (-y) = A y)
    (h : ∀ y, rad y = rad x → A (f.run y) = c • f.run (A y)) :
    arch A (f.run x) = c * arch A x := by
  have he : arch A x = c * arch A (f.run x) := by
    apply arch_eq (f := fun y => c * arch A (f.run y))
    · intro y hy
      have hz := (f.rad_run y).trans hy
      have hI : ContDiffAt ℝ 1 (arch A) (f.run y) :=
        cd_arch (fun z h => (hd z (h.trans hz)).1)
      have hc' := (f.cd.of_le (show 1 ≤ ω from le_top)).contDiffAt (x := y)
      refine ⟨contDiffAt_const.mul (hI.comp y hc'), ?_⟩
      intro v
      change fderiv ℝ (c • (arch A ∘ f.run)) y v = _
      rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply,
        fderiv_comp y (hI.differentiableAt one_ne_zero) (hc'.differentiableAt one_ne_zero),
        f.der, ContinuousLinearMap.comp_apply, cl_run,
        arch_der _ (ha _ hz), h _ hy, smul_dotProduct, run_dot, run_sq,
        smul_smul, hc, one_smul]
      exact fun z h => hd z (h.trans hz)
    · rw [run_neg, arch_neg, mul_neg]
      rw [rad_run]; exact ha
  rw [he, ← mul_assoc, hc, one_mul]

end Drum.Flip

/-! ### Harmonic area through the axis -/

lemma split_double (a b : Block) : splitForm (double a b) = double a b := by
  rw [splitForm, gram_double, base_double, double]

lemma column_split {m : Mantle} {y : Z}
    (he : splitForm (m (project y)) = m (project y)) :
    splitForm (column m y) = column m y := by
  rw [column, ← he]
  change splitForm (EE.pull _ (double _ _)) = EE.pull _ (double _ _)
  rw [notch, double_pull, split_double]

lemma column_reduced [EE.Theory] {m : Mantle} {y : Z}
    (hy : y 2 ≠ 0) (hf : Firm (m (project y))) (hv : Quiet (column m) y)
    (he : ∀ᶠ z in hood (project y), splitForm (m z) = m z) :
    Reduced (column m) y := by
  refine (column_placed hy hf hv.toIsMetricAt).reduced ?_ hv.vac
  have hs : ∀ᶠ x in hood y, slide (column m x) = 0 := by
    filter_upwards [(tendsto_hood (nice_project y)).eventually he] with x h
    rw [← column_split h, slide, mixed, splitForm, block_fb, mul_zero]
  filter_upwards [hood_hood hs] with z hz a
  have h (i : Fin 2) (j) : D j (fun x => slide (column m x) a i) z = 0 := by
    rw [← D_congr (nice_const (0:ℝ)) (g := fun x => slide (column m x) a i) (x := z)
      (hz.mono fun x hx => by dsimp only; rw [hx]; rfl), D_const]
  rw [h,h]

def breadth (m : Mantle) (x : P) := x 0 * area (m x)

def smoke (m : Mantle) (x : P) : P := rotate (m x) (gradient (breadth m) x)

def coordinates (m : Mantle) (x : P) : P := ![breadth m x, arch (smoke m) x]

namespace Smoke

variable {m : Mantle}

lemma area_column (m : Mantle) (y : Z) :
    area (column m y) = |y 2| * area (m (project y)) := by
  rw [area, column, notch, double_gram, pull_det', angular_det, rt_mul, rt_sq_abs, area]

private lemma sign_patch {y : Z} (hy : y 2 ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ z in hood y, |z 2| = s * z 2 := by
  rcases hy.lt_or_gt with h|h
  · exact ⟨-1, by simp, ((nice_proj 2).neg.eventually_pos (neg_pos.mpr h)).mono
      fun z hz => by rw [abs_of_neg (neg_pos.mp hz), neg_one_mul]⟩
  · exact ⟨1, one_ne_zero, ((nice_proj 2).eventually_pos h).mono fun z hz =>
      by rw [abs_of_pos hz, one_mul]⟩

lemma dArea_column {y : Z} (hn : nice (breadth m) (project y))
    {s : ℝ} (hs : ∀ᶠ z in hood y, |z 2| = s * z 2) :
    dArea (column m) y = s • gradient (breadth m) (project y) := by
  ext i
  have he : (fun z => s * breadth m (project z)) =ᶠ[hood y] area ∘ column m := by
    filter_upwards [hs] with z hz
    rw [Function.comp_apply, area_column, hz, mul_assoc]
    rfl
  have hp := hn.comp (nice_project _)
  rw [dArea, db, ← D_congr ((nice_const s).mul hp) he (bas i),
    D_const_mul _ hp, D_project_bas hn]
  rfl

def curlSmoke (m : Mantle) (x : P) :=
    D 0 (fun z => smoke m z 1) x - D 1 (fun z => smoke m z 0) x

lemma curl_zero {y : Z} (hy : y 2 ≠ 0) (hr : Reduced (column m) y)
    (hn : nice (breadth m) (project y)) (hw : niceV (smoke m) (project y)) :
    curlSmoke m (project y) = 0 := by
  obtain ⟨s,ne,hs⟩ := sign_patch hy
  have he : ∀ᶠ z in hood y,
      rotate (column m z) (dArea (column m) z) = s • smoke m (project z) := by
    filter_upwards [hood_hood hs, (nice_proj 2).eventually_ne hy,
      (tendsto_hood (nice_project y)).eventually hn.eventually] with z hs hz hb
    rw [dArea_column hb hs, smoke, Firm.rotate_eq, Firm.rotate_eq, measureB, measureB,
      column, notch_base hz, Matrix.mulVec_smul, map_smul, smul_comm]
  have hd (i j) :
      s * D j (fun z => smoke m z i) (project y) =
        D (bas j) (fun z => rotate (column m z) (dArea (column m) z) i) y := by
    have hp := (hw i).comp (nice_project _)
    rw [← D_project_bas (hw i), ← D_const_mul s hp]
    exact D_congr ((nice_const s).mul hp) (he.mono fun z h => congrFun h.symm i) (bas j)
  apply (mul_eq_zero.mp _).resolve_left ne
  rw [curlSmoke, mul_sub, hd, hd]
  exact hr.harmonic

lemma isClosed {x : P}
    (hn : nice (breadth m) x) (hw : niceV (smoke m) x)
    (hr : ∀ᶠ z in hood x, z 0 ≠ 0 → Reduced (column m) (dock z)) :
    closed (smoke m) x := by
  have he : curlSmoke m x = 0 := by
    have hc : nice (curlSmoke m) x := ((hw 1).diff 0).sub ((hw 0).diff 1)
    apply zero_through hc 0
    filter_upwards [hn.eventually, hw.eventually,hr] with z hn hw hr hz
    rw [← dock_project z] at hn hw ⊢
    exact curl_zero hz (hr hz) hn hw
  apply closed_of
  have hs : SmoothNear (smoke m) x := SmoothNear.pi.mpr hw
  rw [D_real, D_real, hs.fderiv_pi, hs.fderiv_pi]
  exact sub_eq_zero.mp he

lemma breadth_run {x : P} (f : Flip ℝ)
    (h : m (f.run x) = EE.pull f.robe (m x)) :
    breadth m (f.run x) = f.p * breadth m x := by
  rw [breadth, h, f.area_action, f.run_p, mul_assoc, breadth]

lemma smoke_run {x : P} (f : Flip ℝ)
    (hd : DifferentiableAt ℝ (breadth m) (f.run x))
    (h : ∀ᶠ z in 𝓝 x, m (f.run z) = EE.pull f.robe (m z)) :
    smoke m (f.run x) = f.z • f.run (smoke m x) := by
  rw [smoke, smoke, h.self_of_nhds, f.gradient_run hd (c := f.p), f.rotate_action]
  exact h.mono fun _ h => breadth_run f h

lemma jac_row {g : P → P} {x} (hg : DifferentiableAt ℝ g x) (i) :
    gradient (fun z => g z i) x = jacmat g x i :=
  funext fun _ => pd_apply hg i

lemma coordinates_ref {x : P} {a : ℝ} (hx : 2 < rad x)
    (he : ∀ y, rad y = rad x → m =ᶠ[𝓝 y] Yolk.raw 1 a) :
    coordinates m x = ob 1 (a^2) x := by
  let g := ob 1 (a^2)
  have hw (y) (hy : rad y = rad x) :
      breadth m =ᶠ[𝓝 y] fun z => g z 0 := by
    have hp : 2 < rad y := hy.symm ▸ hx
    filter_upwards [he y hy, continuous_rad.continuousAt.eventually (lt_mem_nhds hp)]
      with z hz hp
    rw [breadth, hz, Yolk.area_raw (by linarith) (by linarith), mul_comm]; rfl
  have hI : arch (smoke m) x = g x 1 := by
    apply arch_eq (f := fun z => g z 1)
    · intro y hy
      have hp : 0 < rad y := by linarith
      have hr : 2 * 1 < rad y := by linarith
      have hs : Egg.Safe 1 (a^2) y := ⟨hp, good_of (sq_nonneg _) hp hr⟩
      have hc : ContDiffAt ℝ 1 g y := hs.cd
      have hd := hc.differentiableAt one_ne_zero
      refine ⟨contDiffAt_pi.mp hc 1, fun v => ?_⟩
      have e : gradient (breadth m) y = jacmat g y 0 := by
        rw [← jac_row hd]
        exact funext fun _ => (hw y hy).pd_eq
      rw [← gradient_dot, jac_row hd, smoke, (he y hy).eq_of_nhds, e]
      rw [show rotate _ _ = _ from Yolk.conjugate_ob hp hr a]
    · simp [g, ob, Egg.cast]
  ext i; fin_cases i
  · exact (hw _ rfl).eq_of_nhds
  · exact hI

end Smoke

/-! ### Seasons

A triple in the meridian representation. First build the
fields, then apply the pointwise vacuum calculations above.
-/

variable {R : ℝ} {n : ℕ} {c : Warp}

lemma Far.circle {x : Hy (V n)} (hx : Far R x) (p : Hy (V n → Prop))
    (h : ∀ y : Hy (V n), Far R y → Ev (p y)) :
    Ev (∀ y, rad y = rad x → p y) := by
  obtain ⟨_,hr,hx⟩ := hx
  filter_upwards [hx, far_ev _ h hr] with _ hx h y hy
  exact h y (hy.symm ▸ hx)

lemma Far.run {x : Hy P} (hx : Far R x) (f : Hy (Flip ℝ)) : Far R (f.run x) :=
  hx.move (.of_forall (f.rad_run x).ge)

lemma Swell.smooth {f : Hy (Run → V n → E)} (hf : Swell R c f) (hr : 0 ≤ R)
    (i : Run) {x : Hy (V n)} (hx : Far R x) : Ev (SmoothNear (f i) x) :=
  hx.germ _ fun _ => hf.cd hr i

lemma Static.smooth [FiniteDimensional ℝ E]
    {f : Hy (Run → V n → E)} (hf : Static R c f) (hr : 0 ≤ R)
    (i : Run) {x : Hy (V n)} (hx : Far R x) : Ev (SmoothNear (f i) x) :=
  hf.swell.smooth hr i hx

/-- Column condition at an off-axis meridian point. -/
def Air (m : Mantle) (x : P) : Prop :=
  x 0 ≠ 0 → ∀ y, project y = x → Quiet (column m) y

structure Tint (m : Mantle) (x : P) : Prop where
  firm : Firm (m x)
  split : splitForm (m x) = m x
  parity (f : Flip ℝ) : m (f.run x) = EE.pull f.robe (m x)
  air : Air m x

structure Season (c : Warp) (m : Hy (Run → Mantle)) : Prop where
  static : Static 3.8 c m
  zero {x : Hy P} : Far 3.8 x → Ev (m 0 x = Yolk.raw 1 0 x)
  one {x : Hy P} : Far 3.8 x → Ev (m 1 x = Yolk.raw 1 (c.ε 0) x)
  tint (i : Run) {x : Hy P} : Far 3.8 x → Ev (Tint (m i) x)

lemma Tint.reduced [EE.Theory] {m : Mantle} {x : P} (h : ∀ᶠ z in 𝓝 x, Tint m z)
    (hp : x 0 ≠ 0) : Reduced (column m) (dock x) := by
  apply column_reduced hp _ (h.self_of_nhds.air hp _ (dock_project x))
  · rw [dock_project]; exact h.mono fun _ h => h.split
  · rw [dock_project]; exact h.self_of_nhds.firm

lemma Scope.zone.egg {S : Scope} {a : P} (ha : S.zone 3.8 a) : 2*S.σ < rad a :=
  ha.mono (by norm_num)

lemma Scope.zone.yolk {S : Scope} {a : P} (ha : S.zone 3.8 a) : Firm (Yolk.raw S.σ 0 a) :=
  Yolk.firm_raw (zone_safe ha).1 ha.egg _

/-- The inverse of the Weyl chart on an exterior region. -/
def reverse (m : Mantle) := back 3.82 (coordinates m)

namespace Season

variable {m : Hy (Run → Mantle)} {x : Hy P} {S : Scope} {a : P}
variable (h : Season c m)
include h

lemma shade₀ (ha : S.zone 3.8 a) :
    m 0 (S.s⁻¹ • a) ≈ₛ Yolk.raw S.σ 0 a := by
  have hd : ContDiffAt ℝ ω (fun s => Yolk.raw s 0 a) S.σ :=
    Yolk.cd_raw contDiffAt_id contDiffAt_const contDiffAt_const (zone_safe ha).1 ha.egg
  refine (S.focus.map hd.continuousAt).congr ?_
  filter_upwards [h.zero (ha.unscale .self), S.pos] with _ e hs
  rw [e, Yolk.raw_scale _ _ _ hs, one_mul, zero_mul]

lemma shade (ha : S.zone 3.8 a) (i) (hx : x ≈ₛ a) :
    m i (S.s⁻¹ • x) ≈ₛ Yolk.raw S.σ 0 a :=
  (h.static S a ha).blur (h.shade₀ ha) i hx

lemma area_static : Static 3.8 c (fun i z => area (m i z)) :=
  fun _ _ ha => (h.static _ _ ha).mapAt (h.shade₀ ha)
    (cd_area contDiffAt_id ha.yolk.gram_neg.ne)

lemma breadth_swell : Swell 3.8 c (fun i => breadth (m i)) := by
  intro S a ha
  refine ((Weave.id.apply 0).mul (h.area_static _ _ ha)).congr fun i z _ =>
    S.ne.mono fun ne => ?_
  dsimp only
  rw [breadth, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc S.s,
    mul_inv_cancel_left₀ ne]

lemma smoke_static : Static 3.8 c (fun i => smoke (m i)) := by
  intro S a ha
  have hg := h.breadth_swell.gradient S a ha
  obtain ⟨_,hb⟩ := hg.exists_blur
  exact ((h.static _ _ ha).pair hg).mapAt ((h.shade₀ ha).pair hb)
    (cd_rotate contDiffAt_fst ha.yolk contDiffAt_snd)

lemma swell : Swell 3.8 c (fun i => coordinates (m i)) := by
  intro S a ha
  apply Weave.pi
  intro j; fin_cases j
  · exact h.breadth_swell _ _ ha
  · exact h.smoke_static.arch _ _ ha

omit h in
private lemma ref (hx : Far 3.8 x) {i} {t : Hy ℝ}
    (he : ∀ y : Hy P, Far 3.8 y → Ev (m i y = Yolk.raw 1 t y)) :
    Ev (coordinates (m i) x = ob 1 (t^2) x) := by
  have e := hx.circle (fun y => m i =ᶠ[𝓝 y] Yolk.raw 1 t) (fun _ hy => hy.germ _ he)
  filter_upwards [e, (hx.mono (by norm_num : (2:ℝ) ≤ 3.8)).lt] with _ h h'
  exact Smoke.coordinates_ref h' h

lemma ref_zero (hx : Far 3.8 x) : Ev (coordinates (m 0) x = reference 1 x) :=
  (ref hx fun _ => h.zero).mono fun he => by rw [he, sq, zero_mul, reference]

lemma ref_one (hx : Far 3.8 x) : Ev (coordinates (m 1) x = ob 1 ((c.ε 0)^2) x) :=
  ref hx fun _ => h.one

lemma pane : Pane 3.8 c (fun i => coordinates (m i)) reference :=
  Egg.pane h.swell fun _ => h.ref_zero

lemma jac_static : Static 3.8 c (fun i => jacmat (coordinates (m i))) :=
  h.swell.mat

lemma jac_shade (ha : S.zone 3.8 a) (i) (hx : x ≈ₛ a) :
    jacmat (coordinates (m i)) (S.s⁻¹ • x) ≈ₛ jacmat (reference S.σ) a :=
  (h.pane.der ha i hx).map (matCL 2 2).symm.continuous.continuousAt

lemma det_pos (i) (hx : Far 3.8 x) : Ev (0 < (jacmat (coordinates (m i)) x).det) := by
  obtain ⟨S,a,ha,hx⟩ := hx.scope (by norm_num)
  have he := ((h.jac_shade ha i hx).map continuous_id.matrix_det.continuousAt).pos
    (zone_safe ha).det_pos
  filter_upwards [he, S.ne] with _ he ne
  simpa only [id_eq, inv_smul_smul₀ ne] using he

lemma image (i) (hx : Far 4.18 x) : Far 3 (coordinates (m i) x) := by
  obtain ⟨S,a,ha,hx⟩ := hx.scope (by norm_num)
  exact (Egg.image ha).far (h.pane.sends (ha.mono (by norm_num)) i hx)

lemma swell_reverse : Swell 2.9 c (fun i => reverse (m i)) :=
  h.pane.swell_back (by norm_num) cover

lemma left (i) (hx : Ev (3.82 ≤ rad x)) :
    Ev (reverse (m i) (coordinates (m i) x) = x) :=
  h.pane.left (by norm_num) hx i

lemma right (i) (hx : Far 2.9 x) :
    Far 3.82 (reverse (m i) x) ∧ Ev (coordinates (m i) (reverse (m i) x) = x) :=
  h.pane.far_right (by norm_num) cover (by norm_num) hx i

lemma far_reverse (i) (hx : Far 2.9 x) : Far 3.8 (reverse (m i) x) :=
  (h.right i hx).1.mono (by norm_num)

end Season

/-- Suitable for the half-circle primitive with equator-odd parity. -/
structure Poised (A : P → P) (x : P) : Prop where
  smooth : SmoothNear A x
  shut : closed A x
  parity (f : Flip ℝ) : A (f.run x) = f.z • f.run (A x)

lemma Poised.even {A x} (h : Poised A x) : A (-x) = A x := by
  rw [← Flip.antipode, h.parity, Flip.antipode]
  exact (neg_one_smul ℝ _).trans (neg_neg _)

structure ArchSpec (A : P → P) (x : P) : Prop where
  der : gradient (arch A) x = A x
  parity (f : Flip ℝ) : arch A (f.run x) = f.z * arch A x

lemma archSpec {A : P → P} {x} (h : ∀ y, rad y = rad x → Poised A y) :
    ArchSpec A x := by
  have hd y hy : ContDiffAt ℝ 1 A y ∧ closed A y :=
    ⟨(h y hy).smooth.contDiffAt.of_le (by simp), (h y hy).shut⟩
  constructor
  · ext i
    change fderiv ℝ (arch A) x (Pi.single i 1) = _
    rw [arch_der hd (h _ rfl).even, dotProduct_single, mul_one]
  · exact fun f => f.arch_run f.z2 hd (fun _ hy => (h _ hy).even) (fun _ hy => (h _ hy).parity f)

lemma Far.arch {x : Hy P} (hx : Far R x) {A : Hy (P → P)}
    (h : ∀ y : Hy P, Far R y → Ev (Poised A y)) :
    Ev (ArchSpec A x) :=
  (hx.circle _ h).mono fun h => archSpec h

namespace Season

variable [EE.Theory] {m : Hy (Run → Mantle)} {x : Hy P} (h : Season c m)
include h

lemma poised (i) (hx : Far 3.8 x) : Ev (Poised (smoke (m i)) x) := by
  have hb := hx.circle _ (fun _ => h.breadth_swell.smooth (by norm_num) i)
  filter_upwards [h.smoke_static.smooth (by norm_num) i hx, hb,
    hx.germ _ (fun _ => h.tint i)] with _ hs hb ht
  exact {
    smooth := hs
    shut := Smoke.isClosed (hb _ rfl) (niceV_real.mpr hs)
      ((eventually_eventually_nhds.mpr ht).mono fun _ hz => Tint.reduced hz)
    parity f := Smoke.smoke_run f (hb _ (f.rad_run _)).differentiableAt
      (ht.mono fun _ hz => hz.parity f)
  }

lemma conjugate (i) (hx : Far 3.8 x) :
    Ev (rotate (m i x) (jacmat (coordinates (m i)) x 0) = jacmat (coordinates (m i)) x 1) := by
  filter_upwards [hx.arch (fun _ => h.poised i), h.swell.smooth (by norm_num) i hx]
    with _ he hd
  rw [← Jac_mat hd.differentiableAt]
  exact he.der.symm

lemma coordinates_run (i) (hx : Far 3.8 x) :
    Ev (∀ f : Flip ℝ, coordinates (m i) (f.run x) = f.run (coordinates (m i) x)) := by
  filter_upwards [hx.arch (fun _ => h.poised i), h.tint i hx] with _ he ht f
  ext j; fin_cases j
  · exact Smoke.breadth_run f (ht.parity f)
  · exact he.parity f

lemma jac_run (i) (hx : Far 3.8 x) :
    Ev (∀ f : Flip ℝ, jacmat (coordinates (m i)) (f.run x) =
      f.plate * jacmat (coordinates (m i)) x * f.plate) := by
  filter_upwards [hx.circle _ (fun _ => h.swell.smooth (by norm_num) i),
    hx.germ (fun z => ∀ f : Flip ℝ, coordinates (m i) (f.run z) = f.run (coordinates (m i) z))
      (fun _ => h.coordinates_run i)] with _ hs he f
  exact f.jac_run (hs _ rfl).differentiableAt (hs _ (f.rad_run _)).differentiableAt
    (he.mono fun _ h => h f)

lemma reverse_run (i) (hx : Far 2.9 x) :
    Ev (∀ f : Flip ℝ, reverse (m i) (f.run x) = f.run (reverse (m i) x)) := by
  have ⟨hy,hey⟩ := h.right i hx
  filter_upwards [hey, h.coordinates_run i (h.far_reverse i hx),
    hy.circle (fun z => reverse (m i) (coordinates (m i) z) = z)
      (fun _ hz => h.left i (hz.lt.mono fun e => e.le))] with _ hey hr hl f
  rw [← hl _ (f.rad_run _), hr, hey]

end Season

/-! ### Meridian chart changes and column condition -/

structure Wrap (f : P → P) (m n : Mantle) (x : P) : Prop where
  smooth : SmoothNear f x
  det : (jacmat f x).det ≠ 0
  rule : ∃ r : ℝ, r ≠ 0 ∧ f x 0 = r * x 0 ∧
    EE.pull (double (angular r) (jacmat f x)) (m (f x)) = n x

section

variable {f g : P → P} {m n' : Mantle} {x : P}

lemma Wrap.chart (h : Wrap f m n' x) : IsChartAt f x :=
  ⟨niceV_real.mpr h.smooth, (Jac_mat h.smooth.differentiableAt).symm ▸ h.det⟩

lemma Wrap.column {y} (h : Wrap f m n' (project y)) :
    pull (plane f) (Drum.column m) y = Drum.column n' y := by
  obtain ⟨_,_,hx,e⟩ := h.rule
  apply plane_pull_eq h.chart.nice hx
  rwa [Jac_mat h.smooth.differentiableAt]

lemma Air.wrap [EE.Theory] (hm : Air m (f x)) (h : ∀ᶠ z in 𝓝 x, Wrap f m n' z) :
    Air n' x := by
  rintro hp y rfl
  have he := h.self_of_nhds
  obtain ⟨_,hr,hx,_⟩ := he.rule
  refine ((hm (hx.trans_ne (mul_ne_zero hr hp)) _ (project_plane f y)).pull
    (plane_chart he.chart)).congr ?_
  exact ((tendsto_hood (nice_project y)).eventually h).mono fun _ h => h.column

lemma angular_one : angular (1:ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma Wrap.reverse (h : Wrap f m n' (g x)) (hg : SmoothNear g x)
    (he : (f ∘ g) =ᶠ[𝓝 x] id) : Wrap g n' m x := by
  have hx : f (g x) = x := he.eq_of_nhds
  have e := he.jacmat_eq
  rw [jacmat_comp h.smooth.differentiableAt hg.differentiableAt, jacmat_id] at e
  refine ⟨hg, right_ne_zero_of_mul (a := (jacmat f (g x)).det) ?_, ?_⟩
  · rw [← Matrix.det_mul, e, Matrix.det_one]; exact one_ne_zero
  obtain ⟨r,hr,hp,hm⟩ := h.rule
  rw [hx] at hp
  refine ⟨r⁻¹, inv_ne_zero hr, ?_, ?_⟩
  · rw [hp, inv_mul_cancel_left₀ hr]
  · rw [← hm, ← pull_mul, double_mul, angular_mul, mul_inv_cancel₀ hr, e,
      angular_one, double_one, pull_one, hx]

end

/-! ### Weyl metric presentation

In the meridian frame the metric in the new coordinates is presented
by three potentials F,B,k. In cylindrical coordinates this is

    −F(dt−A dφ)² + F⁻¹(p² dφ² + exp(2k)(dp²+dz²))

where A=p·B. Using B is convenient for both regularity at the
axis and decay at infinity.
-/

abbrev Hue := ℝ × ℝ × ℝ

lemma Drum.Firm.area_pos {m : Quad} (h : Firm m) : 0 < area m := rt_pos h.gram_neg.ne

namespace Pap

def snow : Hue := (1,0,0)

def hue (m : Quad) (j : Block) : Hue :=
  let g := gram m
  let F := -g 0 0
  (F, g 0 1 / (area m * F), Real.log (F * measureB m / j.det) / 2)

def fiber (F B : ℝ) : Block :=
  !![-F, F*B; F*B, F⁻¹ - F*B^2]

def stone (F B k : ℝ) : Quad :=
  double (fiber F B) ((F⁻¹ * Real.exp (2*k)) • 1)

def cloak (v : Hue) : Quad := stone v.1 v.2.1 v.2.2

def sign (f : Flip ℝ) (v : Hue) : Hue := (v.1, f.p*v.2.1, v.2.2)

variable {F : ℝ}

lemma fiber_symm (F B) : (fiber F B).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma fiber_det (h : F ≠ 0) (B) : (fiber F B).det = -1 := by
  simp only [fiber, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination - mul_inv_cancel₀ h

lemma gram_stone (F B k) : gram (stone F B k) = fiber F B := gram_double ..

lemma base_stone (F B k) :
    base (stone F B k) = (F⁻¹ * Real.exp (2*k)) • (1 : Block) := base_double ..

lemma firm (hF : 0 < F) (B k) : Firm (stone F B k) := by
  have hp := mul_pos (inv_pos.mpr hF) (Real.exp_pos (2*k))
  refine { symm := double_symm (fiber_symm _ _) (by simp [Matrix.IsSymm])
           tt := neg_neg_of_pos hF
           gram_neg := ?_
           base_pos := ?_
           ss := ?_ }
  · rw [gram_stone, fiber_det hF.ne']; norm_num
  · rw [base_stone, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos hp _
  · simpa only [base_stone, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

lemma split (v) : splitForm (cloak v) = cloak v := split_double ..

private lemma sym_calc (a b : Block) (ha : a.IsSymm) (hb : b.IsSymm)
    (e : a.det = b.det) (hne : b 0 0 ≠ 0)
    (hp : a 0 0 = b 0 0) (hq : a 0 1 = b 0 1) : a = b := by
  have hr : a 1 0 = b 1 0 := (ha.apply _ _).trans (hq.trans (hb.apply _ _))
  rw [Matrix.det_fin_two, Matrix.det_fin_two, hp, hq, hr] at e
  ext i j; fin_cases i <;> fin_cases j
  · exact hp
  · exact hq
  · exact hr
  · exact mul_left_cancel₀ hne (sub_left_inj.mp e)

variable {m : Quad} {j : Block}

lemma tint_pos (h : Firm m) (j) : 0 < (hue m j).1 := neg_pos.mpr h.tt

lemma paint_fiber (h : Firm m) (j) :
    EE.pull (angular (area m)) (fiber (hue m j).1 (hue m j).2.1) = gram m := by
  have hb : (gram m).IsSymm := by ext i j; exact h.symm.apply _ _
  apply sym_calc _ _ (pull_symm _ (fiber_symm ..)) hb _ h.tt.ne
  · rw [angular, pull_diag]
    rw [Matrix.cons_val_zero, one_mul, mul_one]
    exact neg_neg _
  · rw [angular, pull_diag]
    change 1 * ((hue m j).1 * (gram m 0 1 / (area m * (hue m j).1))) * area m = _
    rw [one_mul, mul_comm, ← mul_assoc, mul_div_cancel₀]
    exact mul_ne_zero h.area_pos.ne' (tint_pos h j).ne'
  · rw [pull_det', angular_det, fiber_det (tint_pos h j).ne', area, rt_sq,
      abs_of_neg h.gram_neg, mul_neg_one, neg_neg]

lemma paint (h : Firm m) (hd : 0 < j.det) (hc : rotate m (j 0) = j 1) :
    EE.pull (double (angular (area m)) j) (cloak (hue m j)) = splitForm m := by
  have he : (hue m j).1⁻¹ * Real.exp (2 * (hue m j).2.2) = j.det⁻¹ * measureB m := by
    let F := (hue m j).1
    have hp : 0 < F := tint_pos h j
    change F⁻¹ * Real.exp (2 * (Real.log (F * measureB m / j.det) / 2)) = _
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log (div_pos (mul_pos hp h.measure_pos) hd), mul_div_assoc,
      inv_mul_cancel_left₀ hp.ne', div_eq_inv_mul]
  rw [cloak, stone, double_pull, paint_fiber h, he, EE.pull, mul_smul_comm, mul_one,
    smul_mul_assoc, ← smul_smul, h.conformal j hc, inv_smul_smul₀ hd.ne']
  rfl

lemma hue_action (m j) (f : Flip ℝ) :
    hue (EE.pull f.robe m) (f.plate * j * f.plate) = sign f (hue m j) := by
  have e : (f.plate * j * f.plate).det = j.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, Flip.plate_det,
      ← sq, f.spread, one_mul]
  simp only [hue, f.gram_action, f.hat_p, f.measure_action, f.area_action, angular,
    pull_diag, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, e, sign]
  rw [mul_comm _ f.p, mul_div_assoc]

lemma cd_hue {M : E → Quad} {L : E → Block}
    (hm : ContDiffAt ℝ k M e) (hj : ContDiffAt ℝ k L e)
    (h : Firm (M e)) (hd : 0 < (L e).det) :
    ContDiffAt ℝ k (fun x => hue (M x) (L x)) e :=
  have hg := cd_gram hm
  have hF := (hg.matrix_elem 0 0).neg
  have hp := tint_pos h (L e)
  have hv := (hF.mul (cd_measure hm h)).div hj.matrix_det hd.ne'
  hF.prodMk (((hg.matrix_elem 0 1).div ((cd_area hm h.gram_neg.ne).mul hF)
    (mul_pos h.area_pos hp).ne').prodMk
      ((hv.log (div_pos (mul_pos hp h.measure_pos) hd).ne').div_const _))

def profile (s : ℝ) (x : P) := hue (Yolk.raw s 0 x) (jacmat (reference s) x)

lemma profile_zero (x) : profile 0 x = snow := by
  have h : reference 0 = id := by
    ext y i
    fin_cases i <;> simp [reference, ob, Egg.cast, l, delta]
  have e : base (Yolk.raw 0 0 x) = 1 := by
    simp [Yolk.raw, Yolk.base_seed, Yolk.sig, panel, delta]
  rw [profile, h, jacmat_id, hue]
  have hv : measureB (Yolk.raw 0 0 x) = 1 := by
    rw [measureB, e, Matrix.det_one]
    change √|1| = 1; simp
  rw [hv]
  simp [Yolk.raw, Yolk.gram_seed, Yolk.shell, snow]

lemma cd_profile {S : Scope} {a} (ha : S.zone 3.8 a) :
    ContDiffAt ℝ ω (Function.uncurry profile) (S.σ,a) := by
  refine cd_hue (Yolk.cd_raw contDiffAt_fst contDiffAt_const contDiffAt_snd
    (zone_safe ha).1 ha.egg) ?_ ha.yolk (zone_safe ha).det_pos
  have hc : ContDiffAt ℝ ω (Function.uncurry (fun p : ℝ × P => reference p.1))
      ((S.σ,a),a) :=
    cd_ob contDiffAt_fst.fst contDiffAt_const contDiffAt_snd (zone_safe ha)
  exact (matCL 2 2).symm.contDiff.contDiffAt.comp _
    (hc.fderiv (g := Prod.snd) contDiffAt_snd le_top)

end Pap

/-- Conormal decay to a limit, also for the secants. -/
def Fade (R : ℝ) (c : Warp) (f : Hy (Run → V n → E)) (b : E) : Prop :=
  ∀ (S : Scope) (a : V n), S.zone R a →
    Weave False c (fun i z => S.fee⁻¹ • (f i (S.s⁻¹ • z) - b)) a

def Pin.first : Pin (ℝ × E) := ⟨.fst ℝ ℝ E,(1,0),rfl⟩

namespace Scope

variable (S : Scope)

lemma fee_ne : Ev (S.fee ≠ 0) := S.fee_pos.mono fun h => h.ne'

lemma fee_ratio : S.fee⁻¹ * S.s ≈ₛ S.σ ^ (0.2:ℝ) := by
  refine (S.focus.map (continuousAt_id.rpow_const (.inr (by norm_num :
    (0:ℝ) ≤ 0.2)))).congr ?_
  exact S.pos.mono fun hp => by
    rw [id_eq, show (0.2:ℝ) = 1-0.8 by norm_num, Real.rpow_sub hp, Real.rpow_one,
      div_eq_inv_mul, fee]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma unwarp {Q : Prop} {f : Hy (Run → F → E)} {a}
    (h : Weave Q (S.warp c) f a) : Weave Q c f a :=
  h.stretch (fun _ => (S.fee_blur.bound.mul .rfl).trans (.of_ev_eq (.of_forall (one_mul _))))

variable [FiniteDimensional ℝ E]

lemma fade_chart {g : ℝ × F → E} {a} (hg : ContDiffAt ℝ ω g (S.σ,a))
    (hz : ∀ x, g (0,x) = 0) (c : Warp) :
    Weave False c (fun _ x => S.fee⁻¹ • g (S.s,x)) a := by
  have hc : ContDiffAt ℝ ω (Pin.first.div g) (S.σ,a) := by
    rw [← sheen_of True.intro] at hg ⊢
    exact Pin.first.cd_div hg (.of_forall (by rintro ⟨s,x⟩ (rfl : s = 0); exact hz x))
  refine ((Weave.const S.fee_ratio.bounded).smul
    (((Weave.const S.focus.bounded).pair Weave.id).mapAt (S.focus.pair .self) hc)).congr ?_
  intro _ x _
  exact S.ne.mono fun hp => by
    rw [← smul_smul]
    congr 1
    exact Pin.first.cancel (a := (S.s,x)) (f := g) fun h => (hp h).elim

end Scope

lemma Static.fade [FiniteDimensional ℝ E] {f : Hy (Run → V n → E)} {b}
    (h : Static R c f)
    (ha : ∀ (S : Scope) a, S.zone R a →
      Silk False (fun z => S.fee⁻¹ • (f 0 (S.s⁻¹ • z) - b)) a) :
    Fade R c f b :=
  fun S a hz =>
    ((h _ _ hz).sub (.const Blur.self.bounded)).rescale (ha S a hz)
      (fun _ => .of_ev_eq (S.fee_ne.mono fun hp => inv_mul_cancel_left₀ hp _))

open Pap

abbrev Dye := P → Hue

/-- A Weyl metric packet on the meridian. -/
structure Prism (c : Warp) (v : Hy (Run → Dye)) : Prop where
  fade : Fade 2.9 c v snow
  rich (i : Run) {x : Hy P} : Far 2.9 x → ∃ b > 0, (v i x).1 ≈ₛ b
  parity (i : Run) {x : Hy P} : Far 2.9 x →
    Ev (∀ f : Flip ℝ, v i (f.run x) = sign f (v i x))
  air (i : Run) {x : Hy P} : Far 2.9 x → Ev (Air (cloak ∘ v i) x)

def pigment (m : Mantle) (x : P) := hue (m x) (jacmat (coordinates m) x)

def dye (m : Mantle) (y : P) := pigment m (reverse m y)

namespace Season

variable {m : Hy (Run → Mantle)} {x : Hy P} {S : Scope} {a : P}
variable (h : Season c m)
include h

lemma pigment_static : Static 3.8 c (fun i => pigment (m i)) :=
  fun _ _ ha => ((h.static _ _ ha).pair (h.jac_static _ _ ha)).mapAt
    ((h.shade₀ ha).pair (h.jac_shade ha 0 .self))
    (cd_hue contDiffAt_fst contDiffAt_snd ha.yolk (zone_safe ha).det_pos)

lemma pigment_ref (ha : S.zone 3.8 a) (hx : x ≈ₛ a) :
    Ev (pigment (m 0) (S.s⁻¹ • x) = profile S.s x) := by
  have hz := ha.unscale hx
  filter_upwards [S.pos, h.zero hz,
    hz.germ (fun z => coordinates (m 0) z = reference 1 z) (fun _ => h.ref_zero)]
    with _ hs he hg
  rw [pigment, he, Filter.EventuallyEq.jacmat_eq hg, Yolk.raw_scale _ _ _ hs, profile]
  unfold reference jacmat pd
  rw [der_smul hs, one_mul, zero_mul, zero_mul]

lemma pigment_fade : Fade 3.8 c (fun i => pigment (m i)) snow := by
  refine h.pigment_static.fade fun S a ha => ?_
  have hc : ContDiffAt ℝ ω (fun p : ℝ × P => profile p.1 p.2 - snow) (S.σ,a) :=
    (cd_profile ha).sub contDiffAt_const
  refine ((S.fade_chart hc (fun x => sub_eq_zero.mpr (profile_zero _)) c).leg 0).congr
    fun _ hx => (h.pigment_ref ha hx).mono fun he => ?_
  dsimp only
  rw [he]

lemma dye_fade : Fade 2.9 c (fun i => dye (m i)) snow := by
  intro S a ha
  obtain ⟨b,hb,rfl⟩ := cover _ _ ha
  refine ((h.pigment_fade _ _ (hb.mono (by norm_num))).comp
    (S.unwarp (h.swell_reverse _ _ ha))
    (h.pane.right (by norm_num) hb 0 .self).1).congr ?_
  intro i z _
  exact S.ne.mono fun ne => by dsimp only; rw [inv_smul_smul₀ ne, dye]

lemma dye_rich (i) (hx : Far 2.9 x) :
    ∃ b > 0, (dye (m i) x).1 ≈ₛ b := by
  obtain ⟨S,a,ha,hy⟩ := (h.far_reverse i hx).scope (by norm_num)
  have hc : ContDiffAt ℝ ω (fun z : Quad => -gram z 0 0) (Yolk.raw S.σ 0 a) :=
    ((cd_gram contDiffAt_id).matrix_elem 0 0).neg
  refine ⟨_, neg_pos.mpr ha.yolk.tt, ((h.shade ha i hy).map hc.continuousAt).congr ?_⟩
  exact S.ne.mono fun ne => by rw [inv_smul_smul₀ ne]; rfl

variable [EE.Theory]

lemma dye_run (i) (hx : Far 2.9 x) :
    Ev (∀ f : Flip ℝ, dye (m i) (f.run x) = sign f (dye (m i) x)) := by
  have hy := h.far_reverse i hx
  filter_upwards [h.tint i hy, h.jac_run i hy, h.reverse_run i hx]
    with _ ht hj hr f
  rw [dye, dye, hr, pigment, ht.parity, hj, hue_action, pigment]

lemma painting (i) (hx : Ev (3.82 ≤ rad x)) :
    Ev (EE.pull (double (angular (area (m i x))) (jacmat (coordinates (m i)) x))
      (cloak (dye (m i) (coordinates (m i) x))) = m i x) := by
  have hz : Far 3.8 x := ⟨3.82, by norm_num, hx⟩
  filter_upwards [h.tint i hz, h.conjugate i hz, h.det_pos i hz, h.left i hx] with _ ht hc hd hl
  rw [dye, hl, pigment, paint ht.firm hd hc, ht.split]

lemma wrap (i) (hx : Far 3.82 x) :
    Ev (Wrap (coordinates (m i)) (cloak ∘ dye (m i)) (m i) x) := by
  have hz : Far 3.8 x := hx.mono (by norm_num)
  filter_upwards [h.tint i hz, h.det_pos i hz, h.swell.smooth (by norm_num) i hz,
    h.painting i (hx.lt.mono fun hx => hx.le)] with _ ht hd hs hp
  exact ⟨hs,hd.ne',_,ht.firm.area_pos.ne',mul_comm (x 0) _,hp⟩

lemma unwrap (i) (hx : Far 2.9 x) :
    Ev (Wrap (reverse (m i)) (m i) (cloak ∘ dye (m i)) x) := by
  filter_upwards [h.wrap i (h.right i hx).1, h.swell_reverse.smooth (by norm_num) i hx,
    hx.germ (fun z => coordinates (m i) (reverse (m i) z) = z)
      (fun _ hz => (h.right i hz).2)] with _ hw hs he
  exact hw.reverse hs he

lemma prism : Prism c (fun i => dye (m i)) where
  fade := h.dye_fade
  rich i := h.dye_rich i
  parity i := h.dye_run i
  air i _ hx := by
    filter_upwards [h.tint i (h.far_reverse i hx), hx.germ _ (fun _ => h.unwrap i)] with _ ht hu
    exact ht.air.wrap hu

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
