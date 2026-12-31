module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Infinitesimal spin transport

Differentiation of screen pairs along light. The covariant derivative,
projected to the screen, preserves the screen metric and in a moving
orthonormal pair has a rate `a`, the rate of turn of parallel frames
relative to it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Bichar _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def covariant (g : Met) (z x : ℝ → V 4) (t : ℝ) : V 4 :=
  deriv x t + Coord.christApply g (z t) (deriv z t) (x t)

structure Turns (g : Met) (z : ℝ → V 4) (p : ℝ → V 3) (e : ℝ → Pair) (t a : ℝ) : Prop where
  pos : Pos (g (z t)) (p t) (e t)
  diff (i) : DifferentiableAt ℝ (fun u => e u i) t
  first : proj (g (z t)) (p t) (covariant g z (fun u => e u 0) t) = -(a • e t 1)
  second : proj (g (z t)) (p t) (covariant g z (fun u => e u 1) t) = a • e t 0

/-- Null line parallel at an instant (the null direction need not be the
curve tangent here). -/
structure Straight (g : Met) (z : ℝ → V 4) (p : ℝ → V 3) (t : ℝ) : Prop where
  regular : Regular g (z t)
  diff : DifferentiableAt ℝ z t
  ne : p t ≠ 0
  diff_tang : DifferentiableAt ℝ (fun u => tang (g (z u)) (p u)) t
  straight : proj (g (z t)) (p t) (covariant g z (fun u => tang (g (z u)) (p u)) t) = 0

section Along
variable {g : Met} {z x y : ℝ → V 4} {p : ℝ → V 3} {e f : ℝ → Pair} {t a b : ℝ}

lemma covariant_add (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    covariant g z (fun u => x u + y u) t = covariant g z x t + covariant g z y t := by
  unfold covariant
  rw [deriv_fun_add hx hy, Coord.christApply_add_right, add_add_add_comm]

lemma covariant_sub (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    covariant g z (fun u => x u - y u) t = covariant g z x t - covariant g z y t := by
  unfold covariant
  rw [deriv_fun_sub hx hy, Coord.christApply_sub_right]
  abel

lemma covariant_smul {c : ℝ → ℝ} (hc : DifferentiableAt ℝ c t) (hx : DifferentiableAt ℝ x t) :
    covariant g z (fun u => c u • x u) t = c t • covariant g z x t + deriv c t • x t := by
  unfold covariant
  rw [deriv_fun_smul hc hx, Coord.christApply_smul_right, smul_add]
  exact add_right_comm ..

lemma covariant_congr (h : x =ᶠ[𝓝 t] y) :
    covariant g z x t = covariant g z y t := by
  rw [covariant, covariant, h.deriv_eq, h.self_of_nhds]

lemma covariant_comp {τ : ℝ → ℝ} {s} (hz : DifferentiableAt ℝ z (τ s))
    (hx : DifferentiableAt ℝ x (τ s)) (hτ : DifferentiableAt ℝ τ s) :
    covariant g (z ∘ τ) (x ∘ τ) s = deriv τ s • covariant g z x (τ s) := by
  unfold covariant
  rw [(hx.hasDerivAt.scomp s hτ.hasDerivAt).deriv,
      (hz.hasDerivAt.scomp s hτ.hasDerivAt).deriv, Coord.christApply_smul_left, smul_add]
  rfl

lemma Straight.beam (h : Straight g z p t) : Beam (g (z t)) (p t) :=
  ⟨h.regular.sliced, h.ne⟩

lemma Straight.proj_diff (h : Straight g z p t) (hx : DifferentiableAt ℝ x t) :
    DifferentiableAt ℝ (fun u => proj (g (z u)) (p u) (x u)) t :=
  hx.sub ((differentiableAt_pi.mp hx 0).smul h.diff_tang)

lemma Straight.proj_covariant (h : Straight g z p t) (hx : DifferentiableAt ℝ x t) :
    proj (g (z t)) (p t) (covariant g z (fun u => proj (g (z u)) (p u) (x u)) t)
      = proj (g (z t)) (p t) (covariant g z x t) := by
  have d := differentiableAt_pi.mp hx 0
  change proj _ _ (covariant _ _ (fun u => x u - _ • _) _) = _
  rw [covariant_sub hx (d.fun_smul h.diff_tang), covariant_smul d h.diff_tang, proj_sub,
      proj_add, proj_smul, proj_smul, h.straight, proj_tang, smul_zero, smul_zero, add_zero,
      sub_zero]

lemma metric {q : V 4} (hg : Regular g q) : Coord.IsMetricAt 1 g q :=
  ⟨hg.cd.of_le (by decide), hg.sliced_near.mono fun _ h => h.isSymm, hg.sliced.det_ne⟩

variable [CurvatureAPI]

lemma hasDerivAt_bil (hg : Regular g (z t)) (hz : DifferentiableAt ℝ z t)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    HasDerivAt (fun u => bil (g (z u)) (x u) (y u))
      (bil (g (z t)) (covariant g z x t) (y t) + bil (g (z t)) (x t) (covariant g z y t)) t := by
  have m := metric hg
  have d := (m.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt
  have D := d.bil hx.hasDerivAt hy.hasDerivAt
  erw [m.bil_fderiv] at D
  rw [covariant, covariant, bil_add_left, bil_add_right]
  convert! D using 1
  dsimp
  abel

lemma hasDerivAt_screen (hg : Regular g (z t)) (hz : DifferentiableAt ℝ z t)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    {m : V 3} (hm : m ≠ 0) (xt : Trans m (x t)) (yt : Trans m (y t)) :
    HasDerivAt (fun u => bil (g (z u)) (x u) (y u))
      (bil (g (z t)) (proj (g (z t)) m (covariant g z x t)) (y t) +
        bil (g (z t)) (x t) (proj (g (z t)) m (covariant g z y t))) t := by
  have b : Beam (g (z t)) m := ⟨hg.sliced, hm⟩
  rw [bil_proj_left (b.bil_zero yt), b.bil_proj_right (b.bil_zero xt)]
  exact hasDerivAt_bil hg hz hx hy

lemma Straight.perp (h : Straight g z p t) (hx : DifferentiableAt ℝ x t)
    (he : ∀ᶠ u in 𝓝 t, bil (g (z u)) (tang (g (z u)) (p u)) (x u) = 0) :
    bil (g (z t)) (tang (g (z t)) (p t)) (covariant g z x t) = 0 := by
  have D := hasDerivAt_bil h.regular h.diff h.diff_tang hx
  rw [← bil_proj_left he.self_of_nhds, h.straight, bil_zero_left, zero_add] at D
  exact D.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)

lemma Straight.turns (h : Straight g z p t)
    (he : ∀ᶠ u in 𝓝 t, Pos (g (z u)) (p u) (e u))
    (d : ∀ i, DifferentiableAt ℝ (fun u => e u i) t)
    (ea : bil (g (z t)) (covariant g z (fun u => e u 1) t) (e t 0) = a) :
    Turns g z p e t a := by
  have b := h.beam
  have s := he.self_of_nhds
  let D i := proj (g (z t)) (p t) (covariant g z (fun u => e u i) t)
  have T (i) : Trans (p t) (D i) := by
    refine b.trans_proj_iff.mpr (h.perp (d i) ?_)
    filter_upwards [he, h.diff.continuousAt.eventually h.regular.sliced_near] with u hu m
    exact Beam.bil_zero ⟨m, hu.ne⟩ (hu.trans i)
  have eq (i j) :
      bil (g (z t)) (e t i) (D j) + bil (g (z t)) (e t j) (D i) = 0 := by
    rw [bil_comm b.sliced.isSymm]
    exact (hasDerivAt_screen h.regular h.diff (d j) (d i) b.ne (s.trans j) (s.trans i)).unique
      ((hasDerivAt_const t _).congr_of_eventuallyEq (he.mono fun _ h' => h'.gram j i))
  have diag (i) : bil (g (z t)) (e t i) (D i) = 0 := by linarith [eq i i]
  have p01 : bil (g (z t)) (e t 0) (D 1) = a := by
    rw [bil_comm b.sliced.isSymm, bil_proj_left (b.bil_zero (s.trans 0))]
    exact ea
  have p10 : bil (g (z t)) (e t 1) (D 0) = -a := eq_neg_of_add_eq_zero_left
    (p01 ▸ eq 1 0)
  refine ⟨s, d, ?_, ?_⟩
  · change D 0 = _
    rw [← s.vec_coord b.ne (T 0)]
    simp [vec, coord, diag, p10]
  · change D 1 = _
    rw [← s.vec_coord b.ne (T 1)]
    simp [vec, coord, diag, p01]

end Along

namespace Turns

variable {g : Met} {z x : ℝ → V 4} {p : ℝ → V 3} {e f : ℝ → Pair} {t a b : ℝ}
variable (h : Turns g z p e t a)
include h

lemma coord_deriv [CurvatureAPI] (hg : Regular g (z t)) (hz : DifferentiableAt ℝ z t)
    (hx : DifferentiableAt ℝ x t) (xt : Trans (p t) (x t)) :
    HasDerivAt (fun u => coord (g (z u)) (e u) (x u))
      (coord (g (z t)) (e t) (proj (g (z t)) (p t) (covariant g z x t))
        + a • (coord (g (z t)) (e t) (x t) * Complex.I)) t := by
  have A (i) := hasDerivAt_screen hg hz (h.diff i) hx h.pos.ne (h.pos.trans i) xt
  have B := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t ((A 0).prodMk (A 1))
  rw [h.first, h.second, bil_neg_left, bil_smul_left, bil_smul_left] at B
  convert! B using 1
  apply Complex.ext <;> simp [coord, add_comm]

lemma ratio_deriv [CurvatureAPI] (hg : Regular g (z t)) (hz : DifferentiableAt ℝ z t)
    (k : Turns g z p f t b) :
    HasDerivAt (fun u => ratio (g (z u)) (e u) (f u))
      ((a - b) • (ratio (g (z t)) (e t) (f t) * Complex.I)) t := by
  have D := h.coord_deriv hg hz (k.diff 0) (k.pos.trans 0)
  have E : coord (g (z t)) (e t) (f t 1) = ratio (g (z t)) (e t) (f t) * Complex.I := by
    conv => lhs; rw [← h.pos.rot_ratio k.pos]
    rw [rot_second, h.pos.coord_vec]
  rw [k.first, ← neg_smul, coord_smul, E, ← ratio, add_comm,
      ← add_smul, ← sub_eq_add_neg] at D
  exact D

lemma covariant_vec {c : ℝ → ℂ} {c' : ℂ} (dc : HasDerivAt c c' t) :
    proj (g (z t)) (p t) (covariant g z (fun u => vec (e u) (c u)) t) =
      vec (e t) (c' - a • (c t * Complex.I)) := by
  have R : HasDerivAt (fun u => (c u).re) c'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dc
  have I : HasDerivAt (fun u => (c u).im) c'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dc
  have r := R.differentiableAt
  have i := I.differentiableAt
  unfold vec
  rw [covariant_add (r.fun_smul (h.diff 0)) (i.fun_smul (h.diff 1)),
      covariant_smul r (h.diff 0), covariant_smul i (h.diff 1), R.deriv, I.deriv]
  simp only [proj_add, proj_smul, h.first, h.second, (h.pos.trans _).proj,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  module

lemma rotate {θ : ℝ → ℝ} {θ' : ℝ} (d : HasDerivAt θ θ' t) :
    Turns g z p (fun u => rot (e u) (cis (θ u))) t (a - θ') := by
  have D : HasDerivAt (fun u => cis (θ u)) (θ' • (cis (θ t) * Complex.I)) t :=
    (hasDerivAt_cis _).scomp t d
  refine ⟨h.pos.rotate (norm_cis _), ?_, ?_, ?_⟩
  · exact differentiableAt_pi.mp ((contDiff_rot (m := 1)).differentiable (by simp)
      |>.differentiableAt |>.comp t ((differentiableAt_pi.mpr h.diff).prodMk D.differentiableAt))
  · simp only [rot_first, rot_second]
    rw [h.covariant_vec D, ← neg_smul, ← vec_smul, neg_sub, sub_smul]
  · simp only [rot_first, rot_second]
    have DI : HasDerivAt (fun u => cis (θ u) * Complex.I)
        ((θ' • (cis (θ t) * Complex.I)) * Complex.I) t := D.mul_const _
    rw [h.covariant_vec DI, ← vec_smul, smul_mul_assoc, mul_assoc,
        Complex.I_mul_I, mul_neg_one, smul_neg, smul_neg, neg_sub_neg, sub_smul]

lemma congr (eq : e =ᶠ[𝓝 t] f) : Turns g z p f t a := by
  have eq' i : (fun u => f u i) =ᶠ[𝓝 t] fun u => e u i :=
    eq.symm.mono fun _ hu => congrFun hu i
  refine ⟨eq.self_of_nhds ▸ h.pos, fun i => (h.diff i).congr_of_eventuallyEq (eq' i), ?_, ?_⟩
  · rw [covariant_congr (eq' 0), h.first, eq.self_of_nhds]
  · rw [covariant_congr (eq' 1), h.second, eq.self_of_nhds]

lemma rate (hg : Sliced (g (z t))) :
    bil (g (z t)) (covariant g z (fun u => e u 1) t) (e t 0) = a := by
  have b : Beam (g (z t)) (p t) := ⟨hg, h.pos.ne⟩
  rw [← bil_proj_left (b.bil_zero (h.pos.trans 0)), h.second, bil_smul_left, h.pos.gram,
      ite_eq_left rfl, mul_one]

omit h in
lemma comp {τ : ℝ → ℝ} (hz : DifferentiableAt ℝ z (τ t))
    (he : Turns g z p e (τ t) a) (d : HasDerivAt τ b t) :
    Turns g (z ∘ τ) (p ∘ τ) (e ∘ τ) t (b * a) := by
  have dτ := d.differentiableAt
  have k i : covariant g (z ∘ τ) (fun u => (e ∘ τ) u i) t = b •
      covariant g z (fun u => e u i) (τ t) := by
    rw [← d.deriv]; exact covariant_comp hz (he.diff i) dτ
  refine ⟨he.pos, fun i => (he.diff i).comp t dτ, ?_, ?_⟩
  · rw [k, proj_smul]
    simp only [Function.comp_apply, he.first, smul_neg, mul_smul]
  · rw [k, proj_smul]
    simp only [Function.comp_apply, he.second, mul_smul]

end Turns

/-! ## Shear

Express angular columns of a bundle in screen coordinates. For an
optical (Lagrangian) bundle the connection rate of the screen is read
off from the skew part of the angular derivative. Allow an extra
per-column dilation rate, as in a Floquet reduction.
-/

def readout (G : Mat 4 4) (e Y : Pair) : Mat 2 2 := Matrix.of fun i j => bil G (e i) (Y j)

def skew (A : Mat 2 2) : ℝ := (A 1 0 - A 0 1) / 2

def rotMat (w : ℂ) : Mat 2 2 := !![w.re, -w.im; w.im, w.re]

def initial (Q : Mat 2 2) : ℂ := ⟨Q 0 0, Q 1 0⟩

def resetAngle (E R : Mat 2 2) : ℝ := -(initial (R * E⁻¹)).arg

open scoped ComplexConjugate

section Plane
variable (w w' : ℂ)

lemma rotMat_one : rotMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

lemma rotMat_det : (rotMat w).det = ‖w‖ ^ 2 := by
  simp [rotMat, Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply]

lemma rotMat_mul : rotMat (w * w') = rotMat w * rotMat w' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma rotMat_conj : rotMat (conj w) = (rotMat w)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

lemma initial_rotMat : initial (rotMat w) = w := rfl

variable {Q E R : Mat 2 2}

lemma planar_rotation (h : Qᵀ * Q = 1) (hd : 0 < Q.det) :
    rotMat (initial Q) = Q ∧ ‖initial Q‖ = 1 := by
  have det : Q.det = 1 := by
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
    nlinarith
  have inv : Qᵀ = Q.adjugate := by
    calc
      _ = Qᵀ * (Q * Q.adjugate) := by rw [Matrix.mul_adjugate, det, one_smul, mul_one]
      _ = Q.adjugate := by rw [← mul_assoc, h, one_mul]
  rw [Matrix.adjugate_fin_two] at inv
  have Q₁₁ : Q 1 1 = Q 0 0 := congrArg (fun x => x 1 1) inv
  have Q₀₁ : Q 0 1 = -Q 1 0 := congrArg (fun x => x 1 0) inv
  have eq : rotMat (initial Q) = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat, initial, Q₁₁, Q₀₁]
  refine ⟨eq, ?_⟩
  have a := rotMat_det (initial Q)
  rw [eq, det] at a
  nlinarith [norm_nonneg (initial Q)]

lemma resetAngle_self (hE : E.det ≠ 0) : resetAngle E E = 0 := by
  rw [resetAngle, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), ← rotMat_one,
      initial_rotMat, Complex.arg_one, neg_zero]

lemma rotate_reset (hE : 0 < E.det) (hR : 0 < R.det) (h : Rᵀ * R = Eᵀ * E) :
    rotMat (cis (-resetAngle E R)) * E = R := by
  have u : IsUnit E.det := isUnit_iff_ne_zero.mpr hE.ne'
  have hd : 0 < (R * E⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_pos hR (inv_pos.mpr hE)
  have hq : (R * E⁻¹)ᵀ * (R * E⁻¹) = 1 := by
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Rᵀ, h, mul_assoc Eᵀ,
        Matrix.mul_nonsing_inv _ u, mul_one, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ u, Matrix.transpose_one]
  obtain ⟨eq, norm⟩ := planar_rotation hq hd
  rw [resetAngle, neg_neg, cis_arg norm, eq, mul_assoc, Matrix.nonsing_inv_mul _ u, mul_one]

variable {m : ℕ∞ω}

lemma contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ m Complex.arg z := by
  have d : ContDiffAt ℝ m Complex.log z := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  simpa only [Complex.log_im] using show ContDiffAt ℝ m (fun x => (Complex.log x).im) z from
    Complex.imCLM.contDiff.contDiffAt.comp z d

lemma contDiff_initial : ContDiff ℝ m initial :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_matrix.mp contDiff_id 0 0).prodMk (contDiff_matrix.mp contDiff_id 1 0))

lemma contDiffAt_resetAngle (hE : E.det ≠ 0) :
    ContDiffAt ℝ m (fun x => resetAngle x.1 x.2) (E, E) := by
  have h : initial (E * E⁻¹) ∈ Complex.slitPlane := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), ← rotMat_one, initial_rotMat]
    exact Complex.one_mem_slitPlane
  exact ((contDiffAt_arg h).comp (E, E) (contDiff_initial.contDiffAt.comp (E, E)
    (contDiffAt_snd.matrix_mul (contDiffAt_fst.matrix_inv hE)))).neg

lemma skew_add (A B : Mat 2 2) : skew (A + B) = skew A + skew B := by
  simp only [skew, Matrix.add_apply]
  ring

lemma skew_zero_of_symm {A : Mat 2 2} (h : A.IsSymm) : skew A = 0 := by
  rw [skew, h.apply, sub_self, zero_div]

private lemma skew_quotient {D : Mat 2 2} (h : E.det ≠ 0)
    (hs : (Eᵀ * D).IsSymm) : skew (D * E⁻¹) = 0 := by
  have e : D * E⁻¹ = E⁻¹ᵀ * (Eᵀ * D) * E⁻¹ := by
    rw [← mul_assoc E⁻¹ᵀ, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.transpose_one, one_mul]
  rw [e]
  apply skew_zero_of_symm
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hs.eq,
      Matrix.transpose_transpose, mul_assoc E⁻¹ᵀ]

private def skewMat (r : ℝ) : Mat 2 2 := !![0, -r; r, 0]

private lemma skew_skewMat (r : ℝ) : skew (skewMat r) = r := by
  simp [skew, skewMat]

end Plane

section Pair

variable {G : Mat 4 4} {p : V 3} {e : Pair} {m : ℕ∞ω}

lemma contDiff_readout :
    ContDiff ℝ m (fun x : Mat 4 4 × Pair × Pair => readout x.1 x.2.1 x.2.2) :=
  contDiff_matrix.mpr fun i j =>
    contDiff_fst.bil (contDiff_pi.mp contDiff_snd.fst i) (contDiff_pi.mp contDiff_snd.snd j)

lemma readout_rot (G e w Y) :
    readout G (rot e w) Y = rotMat (conj w) * readout G e Y := by
  ext i j
  fin_cases i <;> simp [readout, rot_first, rot_second, vec, bil_neg_left, bil_add_left, bil_smul_left,
    Matrix.mul_apply, Fin.sum_univ_two, rotMat]

lemma Pos.gram_readout {Y : Pair} (h : Pos G p e) (hy : ∀ j, Trans p (Y j)) (X : Pair) :
    (readout G e Y)ᵀ * readout G e X = readout G Y X := by
  ext i j
  change _ = bil G (Y i) (X j)
  rw [← h.inner_coord h.ne (hy i)]
  simp [coord, readout, Matrix.mul_apply, Fin.sum_univ_two]

lemma Pos.det_readout {Y : Pair} (h : Pos G p e) (hy : ∀ j, Trans p (Y j))
    (v : 0 < vol p (Y 0) (Y 1)) : 0 < (readout G e Y).det := by
  have k := vol_vec p e (coord G e (Y 0)) (coord G e (Y 1))
  rw [h.vec_coord h.ne (hy 0), h.vec_coord h.ne (hy 1)] at k
  rw [k, mul_pos_iff_of_pos_right h.pos] at v
  simpa [Matrix.det_fin_two, coord, readout, mul_comm, sub_eq_add_neg] using v

private lemma readout_add_diag (G e X Y) (b : V 2) :
    readout G e X + readout G e Y * Matrix.diagonal b
      = readout G e (fun j => X j + b j • Y j) := by
  ext i j
  simp [readout, bil_add_right, bil_smul_right, mul_comm]

end Pair

section Shear
variable [CurvatureAPI]
variable {g : Met} {z : ℝ → V 4} {p : ℝ → V 3} {e Y : ℝ → Pair} {t a : ℝ}

private lemma readout_deriv (h : Turns g z p e t a)
    (hg : Regular g (z t)) (hz : DifferentiableAt ℝ z t)
    (d : ∀ i, DifferentiableAt ℝ (fun u => Y u i) t)
    (T : ∀ i, Trans (p t) (Y t i)) :
    HasDerivAt (fun u => readout (g (z u)) (e u) (Y u))
      (skewMat a * readout (g (z t)) (e t) (Y t) +
        readout (g (z t)) (e t) (fun i => covariant g z (fun u => Y u i) t)) t := by
  have b : Beam (g (z t)) (p t) := ⟨hg.sliced, h.pos.ne⟩
  have aux {f : ℝ → Mat 2 2} {d : Mat 2 2} :
      (∀ i j, HasDerivAt (fun u => f u i j) (d i j) t) → HasDerivAt f d t := by
    intro h
    exact (hasDerivAt_pi (φ := fun u i j => f u i j) (φ' := fun i j => d i j)).mpr fun i =>
      hasDerivAt_pi.mpr (h i)
  refine aux fun i j => ?_
  have D := hasDerivAt_bil hg hz (h.diff i) (d j)
  convert! D using 1
  rw [← bil_proj_left (b.bil_zero (T j))]
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · rw [h.first, bil_neg_left, bil_smul_left]
    simp [skewMat, readout]
  · rw [h.second, bil_smul_left]
    simp [skewMat, readout]

lemma Turns.shear {b : V 2} (h : Turns g z p e t a)
    (hg : Regular g (z t)) (hz : DifferentiableAt ℝ z t)
    (d : ∀ i, DifferentiableAt ℝ (fun u => Y u i) t)
    (T : ∀ i, Trans (p t) (Y t i))
    (det : (readout (g (z t)) (e t) (Y t)).det ≠ 0)
    (lag : (readout (g (z t)) (Y t)
      (fun i => covariant g z (fun u => Y u i) t + b i • Y t i)).IsSymm) :
    let E := fun u => readout (g (z u)) (e u) (Y u)
    skew ((deriv E t + E t * Matrix.diagonal b) * (E t)⁻¹) = a := by
  dsimp only
  erw [(readout_deriv h hg hz d T).deriv, add_assoc, readout_add_diag, add_mul,
      mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det), mul_one, skew_add,
      skew_skewMat, skew_quotient det, add_zero]
  rw [h.pos.gram_readout T]
  exact lag

end Shear

section Lag
variable [CurvatureAPI]

/-- Spatial variation of the momentum, measured on a transverse
displacement. -/
private lemma transverse_variation {g : Met} {z p}
    (hg : Regular g z) (hp : p ≠ 0)
    {x : V 4} (hx : Trans p x)
    (r : ℝ → V 4) (q : ℝ → V 3) (hr : r 0 = z) (hq : q 0 = p) {y v q'}
    (dr : HasDerivAt r y 0) (dq : HasDerivAt q q' 0)
    (dv : HasDerivAt (fun u => tang (g (r u)) (q u)) v 0) :
    q' ⬝ᵥ sp x = aff (g z) p *
      (bil (g z) (v + Coord.christApply g z (tang (g z) p) y) x
        + bil (g z) (tang (g z) p) (Coord.christApply g z y x)) := by
  subst z p
  have m := metric hg
  have dg := (m.contDiffAt.differentiableAt (by simp)).comp 0 dr.differentiableAt
  have b : Beam (g (r 0)) (q 0) := ⟨hg.sliced, hp⟩
  have da : DifferentiableAt ℝ (fun u => aff (g (r u)) (q u)) 0 := by
    exact ((cd_aff (n := 1) hg.sliced hp).differentiableAt (by simp)).comp 0 (dg.prodMk dq.differentiableAt)
  have df := hasDerivAt_bil hg dr.differentiableAt dv.differentiableAt
    (differentiableAt_const x)
  rw [covariant, covariant, dv.deriv, dr.deriv, deriv_const, zero_add,
      m.christApply_symm y (tang _ _)] at df
  have D := da.hasDerivAt.mul df
  rw [b.bil_zero hx, mul_zero, zero_add] at D
  have Q := dq.dotProduct (hasDerivAt_const 0 (sp x))
  rw [dotProduct_zero, add_zero] at Q
  refine Q.unique (D.congr_of_eventuallyEq ?_)
  filter_upwards [dr.continuousAt.eventually hg.sliced_near, dq.continuousAt.eventually_ne hp]
    with u hu hne
  exact (wav_dot _ _ hx.time).symm.trans (Beam.wav_eval ⟨hu, hne⟩ x)

private def twist (g : Met) (t : ℝ) (a v : Phase) : V 4 :=
  tx 0 (fderiv ℝ (fun e : Phase => Bichar.vel (g (tx t e.1)) e.2) a v)
    + Coord.christApply g (tx t a.1) (tang (g (tx t a.1)) a.2) (tx 0 v.1)

private lemma twist_eval {g : Met} {t : ℝ} {a : Phase}
    (hg : Regular g (tx t a.1)) (hp : a.2 ≠ 0)
    {w : Phase} (hw : taut a w = 0) (v : Phase) :
    taut v w = aff (g (tx t a.1)) a.2 *
      (bil (g (tx t a.1)) (twist g t a v) (tx 0 w.1) +
        bil (g (tx t a.1)) (tang (g (tx t a.1)) a.2)
          (Coord.christApply g (tx t a.1) (tx 0 v.1) (tx 0 w.1))) := by
  let j : ℝ → Phase := fun u => a + u • v
  have j0 : j 0 = a := by simp [j]
  have dj : HasDerivAt j v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
  have hx : Trans a.2 (tx 0 w.1) := ⟨by simp, by rw [sp_tx]; exact hw⟩
  have ma : ContDiffAt ℝ 2 (fun e => (g (tx t e.1), e.2)) a :=
    (hg.cd.comp a ((contDiffAt_const (c := t)).tx contDiffAt_fst)).prodMk contDiffAt_snd
  have df : DifferentiableAt ℝ (fun e : Phase => Bichar.vel (g (tx t e.1)) e.2) a :=
    without_expected_type ((cd_vel (n := 2) hg.sliced hp).comp
      (g := fun x : Mat 4 4 × V 3 => Bichar.vel x.1 x.2) a ma).differentiableAt (by decide)
  have dv := (df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dj j0.symm)
  unfold twist
  nth_rw 1 [taut, ← sp_tx 0 w.1]
  exact transverse_variation hg hp hx (fun u => tx t (j u).1) (fun u => (j u).2)
    (by rw [j0]) (by rw [j0]) ((hasDerivAt_const 0 t).tx dj.fst) dj.snd
    ((hasDerivAt_const 0 (1 : ℝ)).tx dv)

private lemma twist_symm {g : Met} {t : ℝ} {a v w : Phase}
    (hg : Regular g (tx t a.1)) (hp : a.2 ≠ 0)
    (hv : taut a v = 0) (hw : taut a w = 0) (he : dtaut v w = 0) :
    bil (g (tx t a.1)) (tx 0 w.1) (twist g t a v) =
      bil (g (tx t a.1)) (tx 0 v.1) (twist g t a w) := by
  have b : Beam (g (tx t a.1)) a.2 := ⟨hg.sliced, hp⟩
  rw [dtaut, twist_eval hg hp hw, twist_eval hg hp hv,
      (metric hg).christApply_symm, sub_eq_zero] at he
  rw [bil_comm hg.sliced.isSymm, bil_comm hg.sliced.isSymm _ (twist _ _ _ w)]
  exact add_right_cancel (mul_left_cancel₀ b.aff_neg.ne he)

lemma lagrangian {g : Met} {t : ℝ} {a : Phase} {z : ℝ → V 4} {Y : ℝ → Pair} {b : V 2}
    (ez : z t = tx t a.1) (dz : HasDerivAt z (tang (g (z t)) a.2) t)
    (hg : Regular g (z t)) (hp : a.2 ≠ 0)
    (J : Fin 2 → Phase) (tautJ : ∀ i, taut a (J i) = 0)
    (iso : ∀ i j, dtaut (J i) (J j) = 0)
    (ey : ∀ i, Y t i = tx 0 (J i).1)
    (dy : ∀ i, HasDerivAt (fun u => Y u i)
      (tx 0 (fderiv ℝ (fun e : Phase => Bichar.vel (g (tx t e.1)) e.2) a (J i))
        - b i • Y t i) t) :
    (readout (g (z t)) (Y t)
      (fun i => covariant g z (fun u => Y u i) t + b i • Y t i)).IsSymm := by
  have e i : covariant g z (fun u => Y u i) t + b i • Y t i = twist g t a (J i) := by
    rw [covariant, (dy i).deriv, dz.deriv, add_right_comm, sub_add_cancel, ez, ey, twist]
  rw [ez] at hg ⊢
  ext i j
  change bil _ (Y t j) _ = bil _ (Y t i) _
  dsimp only
  rw [e, e, ey, ey]
  exact twist_symm hg hp (tautJ i) (tautJ j) (iso i j)

end Lag

/-! ## Along rays -/

/-- Kinematics at one instant of a bicharacteristic. -/
structure RayJet (g : Met) (z : ℝ → V 4) (p : ℝ → V 3) (t : ℝ) : Prop where
  regular : Regular g (z t)
  ne : p t ≠ 0
  dz : HasDerivAt z (tang (g (z t)) (p t)) t
  dp : HasDerivAt p (force g (z t) (p t)) t

lemma rayJet_of_lives {g s a t} (h : Lives g s a t) :
    RayJet g (fun u => tx u (ray g s a u).1) (fun u => (ray g s a u).2) t :=
  ⟨h.finish.1, h.finish.2, h.base_deriv, h.deriv.snd⟩

namespace RayJet

variable {g : Met} {z : ℝ → V 4} {p : ℝ → V 3} {t : ℝ} (h : RayJet g z p t)
include h

lemma beam : Beam (g (z t)) (p t) := ⟨h.regular.sliced, h.ne⟩

lemma eventually_beam : ∀ᶠ u in 𝓝 t, Beam (g (z u)) (p u) := by
  filter_upwards [h.dz.continuousAt.eventually h.regular.sliced_near,
    h.dp.continuousAt.eventually_ne h.ne] with u hg hp
  exact ⟨hg, hp⟩

lemma jet : HasDerivAt (fun u => (g (z u), p u))
    (fderiv ℝ g (z t) (tang (g (z t)) (p t)), force g (z t) (p t)) t :=
  ((h.regular.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t h.dz).prodMk h.dp

lemma diff_aff : DifferentiableAt ℝ (fun u => aff (g (z u)) (p u)) t :=
  without_expected_type ((cd_aff (n := 1) h.regular.sliced h.ne).differentiableAt (by simp)).comp
    (g := fun x : Mat 4 4 × V 3 => aff x.1 x.2)
    t h.jet.differentiableAt

lemma diff_tang : DifferentiableAt ℝ (fun u => tang (g (z u)) (p u)) t :=
  without_expected_type ((h.beam.cd_tang (m := 1)).differentiableAt (by simp)).comp
    (g := fun x : Mat 4 4 × V 3 => tang x.1 x.2) t h.jet.differentiableAt

variable [CurvatureAPI]

lemma affine :
    covariant g z (fun u => aff (g (z u)) (p u) • tang (g (z u)) (p u)) t = 0 := by
  let X := fun u => aff (g (z u)) (p u) • tang (g (z u)) (p u)
  let D := covariant g z X t
  let T := tang (g (z t)) (p t)
  have dX : DifferentiableAt ℝ X t := h.diff_aff.smul h.diff_tang
  have m := metric h.regular
  have hs (x : V 4) (hx : x 0 = 0) : bil (g (z t)) D x = 0 := by
    have F := hasDerivAt_bil h.regular h.dz.differentiableAt dX (differentiableAt_const x)
    have e : (fun u => bil (g (z u)) (X u) x) =ᶠ[𝓝 t] (fun u => p u ⬝ᵥ sp x) := by
      filter_upwards [h.eventually_beam] with u hu
      rw [show X u = _ • _ from rfl, bil_smul_left, ← hu.wav_eval, wav_dot _ _ hx]
    have k := F.unique ((h.dp.dotProduct (hasDerivAt_const t (sp x))).congr_of_eventuallyEq e)
    change bil _ D _ + bil _ (_ • T) _ = _ at k
    rw [dotProduct_zero, add_zero, h.regular.force h.ne, hamVar, show tx 0 (sp x) = x by
        rw [← hx, tx_sp],
      m.bil_fderiv, bil_comm m.isSymm (Coord.christApply _ _ _ _),
      covariant, deriv_const, zero_add, h.dz.deriv, m.christApply_symm (tang _ _) x, bil_smul_left]
      at k
    unfold T at k
    linear_combination k
  have t0 : bil (g (z t)) D T = 0 := by
    have F := hasDerivAt_bil h.regular h.dz.differentiableAt dX dX
    have e : (fun u => bil (g (z u)) (X u) (X u)) =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [h.eventually_beam] with u hu
      simp only [X, bil_smul_left, bil_smul_right, hu.null, mul_zero]
    have k := F.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
    rw [bil_comm m.isSymm (X t), ← two_mul] at k
    have k' : bil (g (z t)) D (X t) = 0 := (mul_eq_zero.mp k).resolve_left (by norm_num)
    rw [show X t = _ • T from rfl, bil_smul_right] at k'
    exact (mul_eq_zero.mp k').resolve_left h.beam.aff_neg.ne
  change D = _
  refine ext_bil_left m.det_ne fun x => ?_
  have k := hs (proj (g (z t)) (p t) x) (proj_time ..)
  rw [proj, bil_sub_right, bil_smul_right, show tang _ _ = T from rfl, t0, mul_zero, sub_zero] at k
  rw [k, bil_zero_left]

lemma straight : Straight g z p t := by
  refine ⟨h.regular, h.dz.differentiableAt, h.ne, h.diff_tang, ?_⟩
  have k := congrArg (proj (g (z t)) (p t)) h.affine
  rw [covariant_smul h.diff_aff h.diff_tang, proj_add, proj_smul, proj_smul, proj_tang,
      smul_zero, add_zero, proj_eq _ _ (show (0 : V 4) 0 = 0 from rfl)] at k
  exact (smul_eq_zero.mp k).resolve_left h.beam.aff_neg.ne

lemma turns_std {k : Fin 3} (hp : p t k ≠ 0) :
    Turns g z p (fun u => std k (g (z u)) (p u)) t (turn k g (z t) (p t)) := by
  have d i := ((contDiffAt_pi.mp (contDiffAt_std (m := 1) h.regular.sliced hp) i).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h.jet
  refine h.straight.turns ?_ (fun i => (d i).differentiableAt) ?_
  · filter_upwards [h.eventually_beam,
      (continuousAt_pi.mp h.dp.continuousAt k).eventually_ne hp] with u b hp'
    exact std_pos b.sliced hp'
  · rw [covariant, h.dz.deriv]
    exact congrArg (fun a => bil _ (a + _) _) (d 1).deriv

end RayJet

/-! ## Rate factory

The affine formula `turnJet` computes `turn` for differentiable metrics
near a sliced matrix (even if nonsymmetric). It's smooth, linear in the
metric derivative.
-/

structure Patch (k : Fin 3) (G : Mat 4 4) (p : V 3) : Prop where
  nz : p k ≠ 0
  ham : ContDiffAt ℝ 1 (fun x => Bichar.ham x.1 x.2) (G, p)
  std : ContDiffAt ℝ 1 (fun x => Spin.std k x.1 x.2) (G, p)

variable {k : Fin 3} {G : Mat 4 4} {p : V 3} {g : Met} {z : V 4}

lemma patch (h : Sliced G) (hp : p k ≠ 0) : Patch k G p :=
  ⟨hp, cd_ham h (ne_zero_of_patch hp), contDiffAt_std h hp⟩

lemma Patch.eventually (h : Patch k G p) : ∀ᶠ x in 𝓝 (G, p), Patch k x.1 x.2 := by
  have d : ContinuousAt (fun x => x.2 k) (G, p) :=
    continuousAt_pi.mp continuousAt_snd k
  filter_upwards [d.eventually_ne h.nz, h.ham.eventually (by simp), h.std.eventually (by simp)]
    with x hx dh ds
  exact ⟨hx, dh, ds⟩

local notation "Jet" => V 4 →L[ℝ] Mat 4 4

def kick (G : Mat 4 4) (D : Jet) (p : V 3) : V 3 :=
  fun i => -fderiv ℝ (fun x => ham x.1 x.2) (G, p) (D (Pi.single i.succ 1), 0)

lemma force_eq_kick
    (hg : DifferentiableAt ℝ g z)
    (h : DifferentiableAt ℝ (fun x => ham x.1 x.2) (g z, p)) :
    force g z p = kick (g z) (fderiv ℝ g z) p := by
  have d := h.hasFDerivAt.comp z (hg.hasFDerivAt.prodMk (hasFDerivAt_const p z))
  ext i
  exact congrArg Neg.neg (DFunLike.congr_fun d.fderiv (Pi.single i.succ 1))

def connection (G : Mat 4 4) (D : Jet) (v w : V 4) : V 4 := fun i =>
  ∑ j, ∑ k,
    (2⁻¹ * ∑ l, G⁻¹ i l * (D (Pi.single j 1) k l + D (Pi.single k 1) j l -
      D (Pi.single l 1) j k)) * v j * w k

lemma connection_jet : connection (g z) (fderiv ℝ g z) = Coord.christApply g z := rfl

private def factory (k : Fin 3) (G : Mat 4 4) (D : Jet) (p : V 3) : ℝ :=
  let e := std k G p
  let T := tang G p
  let d := fderiv ℝ (fun x => std k x.1 x.2 1) (G, p)
  bil G (d (D T, kick G D p) + connection G D T (e 1)) (e 0)

private lemma turn_eq (h : Patch k (g z) p) (hg : DifferentiableAt ℝ g z) :
    turn k g z p = factory k (g z) (fderiv ℝ g z) p := by
  unfold turn
  rw [force_eq_kick hg (h.ham.differentiableAt (by simp))]
  rfl

private lemma affine_hasF (G : Mat 4 4) (D : Jet) :
    HasFDerivAt (fun x => G + D x) D 0 :=
  D.hasFDerivAt.const_add G

private lemma jet_eq (h : Patch k G p) (D : Jet) : turnJet k G D p = factory k G D p := by
  have e : Patch k ((fun x => G + D x) 0) p := by simpa using h
  have d := affine_hasF G D
  rw [turnJet, turn_eq e d.differentiableAt, d.fderiv, map_zero, add_zero]

lemma turn_jet (h : Patch k (g z) p) (hg : DifferentiableAt ℝ g z) :
    turn k g z p = turnJet k (g z) (fderiv ℝ g z) p := by
  rw [turn_eq h hg, jet_eq h]

variable (G p)

lemma connection_add (D E : Jet) (v w) :
    connection G (D + E) v w = connection G D v w + connection G E v w := by
  ext i
  simp only [connection, Pi.add_apply, add_apply, Matrix.add_apply,
    ← Finset.sum_add_distrib, ← add_mul, ← mul_add]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 3
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  abel

lemma connection_smul (D : Jet) (c : ℝ) (v w) :
    connection G (c • D) v w = c • connection G D v w := by
  ext i
  simp only [connection, Pi.smul_apply, smul_apply, Matrix.smul_apply,
    smul_eq_mul, ← mul_add, ← mul_sub]
  simp_rw [mul_left_comm (G⁻¹ _ _) c, ← Finset.mul_sum, mul_left_comm (2 : ℝ)⁻¹ c,
    mul_assoc c, ← Finset.mul_sum]

lemma kick_add (D E : Jet) : kick G (D + E) p = kick G D p + kick G E p := by
  ext i
  rw [kick, Pi.add_apply, kick, kick, ← neg_add, ← map_add,
      add_apply, Prod.mk_add_mk, add_zero]

lemma kick_smul (D : Jet) (c : ℝ) : kick G (c • D) p = c • kick G D p := by
  ext i
  rw [kick, Pi.smul_apply, kick, smul_neg, ← map_smul,
      smul_apply, Prod.smul_mk, smul_zero]

variable {G p}

lemma turnJet_add (h : Patch k G p) (D E : Jet) :
    turnJet k G (D + E) p = turnJet k G D p + turnJet k G E p := by
  rw [jet_eq h, jet_eq h, jet_eq h]
  dsimp only [factory]
  rw [add_apply, kick_add, connection_add, ← Prod.mk_add_mk, map_add,
      add_add_add_comm, bil_add_left]

lemma turnJet_smul (h : Patch k G p) (D : Jet) (c : ℝ) :
    turnJet k G (c • D) p = c * turnJet k G D p := by
  rw [jet_eq h, jet_eq h]
  dsimp only [factory]
  rw [smul_apply, kick_smul, connection_smul, ← Prod.smul_mk,
      map_smul, ← smul_add, bil_smul_left]

variable {m : ℕ∞ω}
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {G : E → Mat 4 4} {D : E → (Jet)} {T v : E → V 4}

lemma cd_connection (dg : ContDiffAt ℝ m G x) (dd : ContDiffAt ℝ m D x)
    (dt : ContDiffAt ℝ m T x) (dv : ContDiffAt ℝ m v x)
    (h : (G x).det ≠ 0) :
    ContDiffAt ℝ m (fun y => connection (G y) (D y) (T y) (v y)) x := by
  have d (e : V 4) := contDiffAt_matrix.mp (dd.clm_apply (contDiffAt_const (c := e)))
  have a := contDiffAt_matrix.mp (dg.matrix_inv h)
  exact contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    ((contDiffAt_const.mul (ContDiffAt.sum fun l _ => (a i l).mul
      (((d _ k l).add (d _ j l)).sub (d _ j k)))).mul (contDiffAt_pi.mp dt j)).mul
        (contDiffAt_pi.mp dv k)

end

lemma cd_kick (h : Sliced G) (hp : p ≠ 0) (D : Jet) :
    ContDiffAt ℝ m (fun x => kick x.1 x.2.1 x.2.2) (G, D, p) := by
  have F := (cd_ham (n := m+1) h hp).fderiv_right le_rfl |>.comp (G, D, p)
    (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  exact contDiffAt_pi.mpr fun _ => (F.clm_apply
    ((contDiffAt_snd.fst.clm_apply contDiffAt_const).prodMk contDiffAt_const)).neg

lemma cd_turnJet (h : Sliced G) (hp : p k ≠ 0) (D : Jet) :
    ContDiffAt ℝ m (fun x => turnJet k x.1 x.2.1 x.2.2) (G, D, p) := by
  have d : ContDiffAt ℝ m (fun x => (x.1, x.2.2)) (G, D, p) :=
    contDiffAt_fst.prodMk contDiffAt_snd.snd
  have ht := ne_zero_of_patch hp
  have T := (Beam.cd_tang (m := m) (p := p) ⟨h, ht⟩).comp (G, D, p) d
  have b := contDiffAt_pi.mp ((contDiffAt_std (m := m) h hp).comp (G, D, p) d)
  have DF := ((contDiffAt_pi.mp (contDiffAt_std (m := m + 1) h hp) 1).fderiv_right
    le_rfl).comp (G, D, p) d
  have F : ContDiffAt ℝ m (fun x => factory k x.1 x.2.1 x.2.2) (G, D, p) :=
    contDiffAt_fst.bil ((DF.clm_apply ((contDiffAt_snd.fst.clm_apply T).prodMk
      (cd_kick h ht D))).add (cd_connection contDiffAt_fst contDiffAt_snd.fst T (b 1) h.det_ne))
        (b 0)
  exact F.congr_of_eventuallyEq
    ((d.continuousAt.eventually (patch h hp).eventually).mono fun _ hx => jet_eq hx _)

lemma cd_turn (hg : ContDiffAt ℝ (m+1) g z) (hs : Sliced (g z)) (hp : p k ≠ 0) :
    ContDiffAt ℝ m (fun x => turn k g x.1 x.2) (z, p) := by
  have G' := hg.comp (z, p) contDiffAt_fst
  have D := (hg.fderiv_right le_rfl).comp (z, p) contDiffAt_fst
  have F := (cd_turnJet (m := m) hs hp _).comp (z, p)
    ((G'.of_le le_self_add).prodMk (D.prodMk contDiffAt_snd))
  refine F.congr_of_eventuallyEq ?_
  filter_upwards [(G'.prodMk contDiffAt_snd).continuousAt.eventually (patch hs hp).eventually,
    continuousAt_fst.eventually ((hg.of_le (show 1 ≤ _ from le_add_self)).eventually (by simp))]
    with x hx hc
  exact turn_jet hx (hc.differentiableAt (by simp))

/-- Screen rate response to the plane symbol with covector orthogonal
to the ray tangent. The result is a screen-frame momentum derivative
plus a transverse area term. -/
lemma turnJet_plane [CurvatureAPI] (h : Sliced G) (hp : p ≠ 0) (D : Jet) (r w : V 4)
    (hD : ∀ x y z, bil (D x) y z = (r ⬝ᵥ x) * (w ⬝ᵥ y) * (w ⬝ᵥ z))
    (hr : r ⬝ᵥ tang G p = 0) (k : Fin 3) :
    let T := tang G p
    let e := std k G p
    let f := (aff G p / 2 * (w ⬝ᵥ T) ^ 2) • sp r
    let d := fderiv ℝ (fun x => std k x.1 x.2 1) (G, p)
    turnJet k G D p = bil G (d (0, f)) (e 0) +
      (w ⬝ᵥ T) / 2 * ((r ⬝ᵥ e 1) * (w ⬝ᵥ e 0) - (r ⬝ᵥ e 0) * (w ⬝ᵥ e 1)) := by
  intro T e f d
  let g := fun x => G + D x
  have eq : g 0 = G := by simp [g]
  have dg : fderiv ℝ g 0 = D := (affine_hasF G D).fderiv
  have reg : Regular g 0 := by
    have s (x) : (D x).IsSymm := bil_ext fun y z => by
      rw [bil_transpose, hD, hD]; ring
    have c : ContDiffAt ℝ 2 g 0 := contDiffAt_const.add D.contDiff.contDiffAt
    exact ⟨c, c.continuousAt.tendsto.eventually_sliced (by rwa [eq])
      (Eventually.of_forall fun x => h.isSymm.add (s x))⟩
  have dt : D (tang G p) = 0 := bil_ext fun _ _ => by
    rw [hD, hr, zero_mul, zero_mul]; simp [bil]
  have F : force g 0 p = f := by
    have hw (x) : force g 0 p ⬝ᵥ x = f ⬝ᵥ x := by
      rw [reg.force hp, hamVar, eq, dg, hD, dot_tx_zero]
      unfold f T
      rw [smul_dotProduct, smul_eq_mul]
      ring
    exact funext fun i => by simpa using hw (Pi.single i 1)
  have k₂ := (metric reg).bil_christApply (e 0) (tang G p) (e 1)
  rw [eq, dg, hD, hD, hD, hr] at k₂
  change turn k g 0 p = _
  dsimp only [turn]
  rw [eq, dg, dt, F, bil_add_left]
  refine congrArg (_ + ·) ?_
  change bil G _ (e 0) = _
  rw [bil_comm h.isSymm, k₂]
  unfold T
  ring

/-! ## Invariance under rescalings -/

lemma RayJet.exists_path (hg : Regular g z) (hp : p ≠ 0) :
    ∃ (x : ℝ → V 4) (q : ℝ → V 3), z = x 0 ∧ p = q 0 ∧ RayJet g x q 0 := by
  obtain ⟨x, rfl, dx⟩ := exists_curve z (tang (g z) p)
  obtain ⟨q, rfl, dq⟩ := exists_curve p (force g (x 0) p)
  exact ⟨x, q, rfl, rfl, hg, hp, dx, dq⟩

section Scale
variable {z : ℝ → V 4} {p q : ℝ → V 3} {t a c : ℝ} {e : ℝ → Pair}

lemma Turns.rescale (h : Turns g z p e t a) (hc : 0 < c) (eq : q t = c • p t) :
    Turns g z q e t a := by
  have pr : proj (g (z t)) (q t) = proj (g (z t)) (p t) := by
    funext x
    rw [proj, eq, tang_smul _ _ hc, proj]
  exact ⟨by rw [eq]; exact h.pos.rescale hc, h.diff,
    by rw [pr]; exact h.first,
    by rw [pr]; exact h.second⟩

lemma RayJet.rescale (h : RayJet g z p t) (hc : 0 < c) :
    RayJet g z (fun u => c • p u) t where
  regular := h.regular
  ne := smul_ne_zero hc.ne' h.ne
  dz := by rw [tang_smul _ _ hc]; exact h.dz
  dp := by rw [force_smul _ _ _ hc.le]; exact h.dp.const_smul c

end Scale

lemma Turns.unique {z : ℝ → V 4} {p : ℝ → V 3} {e : ℝ → Pair} {t a b : ℝ}
    (h : Turns g z p e t a) (k : Turns g z p e t b) (hg : Sliced (g (z t))) : a = b :=
  (h.rate hg).symm.trans (k.rate hg)

lemma turn_rescale [CurvatureAPI] (hg : Regular g z) (hp : p k ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    turn k g z (c • p) = turn k g z p := by
  obtain ⟨x, q, rfl, rfl, h⟩ := RayJet.exists_path hg (ne_zero_of_patch hp)
  have a := (h.rescale hc).turns_std (show (c • q 0) k ≠ 0 from mul_ne_zero hc.ne' hp)
  simp only [std_rescale hc] at a
  exact a.unique ((h.turns_std hp).rescale hc rfl) hg.sliced

variable [ConformalAPI]

section AlongScale
variable {f : Met} {z x : ℝ → V 4} {p : ℝ → V 3} {e : ℝ → Pair}
  {t a : ℝ} {c : V 4 → ℝ}

lemma covariant_conformal (hg : Coord.IsMetricAt 1 g (z t)) (hf : Coord.IsMetricAt 1 f (z t))
    (d : ContDiffAt ℝ 1 c (z t)) (hc : c (z t) ≠ 0)
    (eq : ∀ᶠ y in 𝓝 (z t), g y = c y ^ 2 • f y)
    (hz : DifferentiableAt ℝ z t) (hx : DifferentiableAt ℝ x t)
    (orth : bil (g (z t)) (deriv z t) (x t) = 0) :
    covariant f z (fun u => c (z u) • x u) t =
      c (z t) • covariant g z x t - fderiv ℝ c (z t) (x t) • deriv z t := by
  have dc : HasDerivAt (fun u => c (z u)) (fderiv ℝ c (z t) (deriv z t)) t :=
    (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt
  have K := hg.conformal_christApply hf d hc eq (deriv z t) (x t)
  rw [orth, zero_smul, sub_zero, smul_sub, sub_eq_iff_eq_add] at K
  rw [covariant_smul dc.differentiableAt hx, dc.deriv, covariant, covariant, smul_add,
      smul_add, K]
  abel

lemma Turns.conformal (h : Turns g z p e t a)
    (hg : Regular g (z t)) (hf : Regular f (z t))
    (d : ContDiffAt ℝ 1 c (z t)) (hc : c (z t) ≠ 0)
    (eq : ∀ᶠ y in 𝓝 (z t), g y = c y ^ 2 • f y)
    (dz : HasDerivAt z (tang (g (z t)) (p t)) t) :
    Turns f z p (fun u => c (z u) • e u) t a := by
  have dc : DifferentiableAt ℝ (fun u => c (z u)) t :=
    (d.differentiableAt (by simp)).comp t dz.differentiableAt
  have b : Beam (g (z t)) (p t) := ⟨hg.sliced, h.pos.ne⟩
  have pr : proj (f (z t)) (p t) = proj (g (z t)) (p t) := by
    funext x
    rw [eq.self_of_nhds, proj, proj, tang_scale (sq_pos_of_ne_zero hc)]
  have law (i) :
      proj (f (z t)) (p t) (covariant f z (fun u => (c (z u) • e u) i) t) =
        c (z t) • proj (g (z t)) (p t) (covariant g z (fun u => e u i) t) := by
    have orth : bil (g (z t)) (deriv z t) (e t i) = 0 := by
      rw [dz.deriv, b.bil_zero (h.pos.trans i)]
    simp only [Pi.smul_apply]
    rw [pr, covariant_conformal (metric hg) (metric hf) d hc eq dz.differentiableAt (h.diff i)
      orth, dz.deriv, proj_sub, proj_smul, proj_smul, proj_tang, smul_zero, sub_zero]
  refine ⟨?_, fun i => dc.smul (h.diff i), ?_, ?_⟩
  · have k := h.pos.conformal (inv_ne_zero hc)
    rw [eq.self_of_nhds, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc), inv_inv] at k
    exact k
  · rw [law, h.first, smul_neg, Pi.smul_apply, smul_comm]
  · rw [law, h.second, Pi.smul_apply, smul_comm]

omit [ConformalAPI] in
lemma RayJet.conformal (h : RayJet g z p t) (hf : Regular f (z t))
    (eq : ∀ᶠ y in 𝓝 (z t), ∃ r : ℝ, 0 < r ∧ g y = r • f y) :
    RayJet f z p t := by
  have x0 : tx (z t 0) (sp (z t)) = z t := tx_sp _
  have a := congrArg Prod.snd (field_conformal (e := (sp (z t), p t)) (s := z t 0)
    (g' := g) (g := f) (by simpa only [x0]))
  simp only [field, x0] at a
  obtain ⟨r, hp, he⟩ := eq.self_of_nhds
  exact ⟨hf, h.ne, by simpa only [he, tang_scale hp] using h.dz, a ▸ h.dp⟩

end AlongScale

omit [ConformalAPI] in
lemma scale_factor {f : Met} (hg : Regular g z) (hf : Regular f z)
    (eq : ∀ᶠ y in 𝓝 z, ∃ r : ℝ, 0 < r ∧ g y = r • f y) :
    ∃ c : V 4 → ℝ, ContDiffAt ℝ 2 c z ∧ 0 < c z ∧ (∀ᶠ y in 𝓝 z, g y = c y ^ 2 • f y) := by
  let v : V 4 := Pi.single 1 1
  have P (G : Mat 4 4) (h : Sliced G) : 0 < bil G v v :=
    h.bil_pos (by simp [v]) (fun he => by simpa [v] using congrFun he 1)
  have b := div_pos (P _ hg.sliced) (P _ hf.sliced)
  refine ⟨fun y => Real.sqrt (bil (g y) v v / bil (f y) v v), ?_, Real.sqrt_pos.mpr b, ?_⟩
  · exact ((hg.cd.bil contDiffAt_const contDiffAt_const).div
      (hf.cd.bil contDiffAt_const contDiffAt_const) (P _ hf.sliced).ne').sqrt b.ne'
  · filter_upwards [eq, hf.sliced_near] with y ⟨r, hr, e⟩ h
    rw [e, smul_bil, mul_div_cancel_right₀ _ (P _ h).ne', Real.sq_sqrt hr.le]

lemma turn_conformal [CurvatureAPI] {f : Met} (hg : Regular g z) (hf : Regular f z)
    (eq : ∀ᶠ y in 𝓝 z, ∃ r : ℝ, 0 < r ∧ g y = r • f y) (hp : p k ≠ 0) :
    turn k g z p = turn k f z p := by
  obtain ⟨x, q, rfl, rfl, h⟩ := RayJet.exists_path hg (ne_zero_of_patch hp)
  obtain ⟨c, dc, hc, e⟩ := scale_factor hg hf eq
  have a := (h.turns_std hp).conformal hg hf (dc.of_le (by decide)) hc.ne' e h.dz
  refine (a.congr ?_).unique ((h.conformal hf eq).turns_std hp) hf.sliced
  have C : ContinuousAt (fun t => c (x t)) 0 := dc.continuousAt.comp h.dz.continuousAt
  filter_upwards [C.eventually (lt_mem_nhds hc), h.dz.continuousAt.eventually e] with u hu he
  change 0 < c (x u) at hu
  rw [he, std_conformal hu, smul_inv_smul₀ hu.ne']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin
