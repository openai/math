module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord.ChordAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Inc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterRot

/-! # The apex frame

In the oscillator delay proof, resolve null rays through a wall apex.
Put the apex in standard position by a phase-space rotation. It leaves
the pair symbol invariant. Now the expectation for such rays can be read
in the horizon representation (`horizon_re`), a simple multiplier on
the rotated wave.

Then we prepare for computing shear via the same frame:

* `tide`: for a chord, with direction specified by a spinor, read off
  the Weyl tidal matrix in a natural moving screen. We express it via
  polarization components of the positive-frequency chiral field
  on this chord and its mirror.
* `sample_beam`: compute this component on coherent states, expressed
  in terms of the rotated oscillator labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open WGeo Inc Spin Chord
open Matrix MeasureTheory
open scoped ComplexConjugate Real Topology

open Complex (I)

section Wall

/-- Apex point. -/
def pole (H : S3) := H * kAxis * H⁻¹

/-- Direction map from standard position. -/
def dir (H : S3) : V 3 →L[ℝ] V 3 := -(matCL 3 3 (S3.rotate H))

variable (H : S3) (n w : V 3)

lemma dir_def : dir H n = -(S3.rotate H *ᵥ n) := rfl

lemma dir_dot : dir H n ⬝ᵥ dir H w = n ⬝ᵥ w := by
  rw [dir_def, dir_def, neg_dotProduct, dotProduct_neg, neg_neg, S3.rotate_dot]

lemma dir_onto : ∃ m, dir H m = w :=
  ⟨dir H⁻¹ w, by rw [dir_def, dir_def, mulVec_neg, neg_neg, mulVec_mulVec,
    ← S3.rotate_mul, mul_inv_cancel, S3.rotate_one, one_mulVec]⟩

lemma pole_val : (pole H).1 = packQ (S3.rotate H *ᵥ e3) 0 := S3.adj_pure H e3

lemma wall : S3.z (pole H) = 0 := by rw [S3.z, pole_val, reQ_packQ]

lemma pole_onto {q : S3} (hq : S3.z q = 0) : ∃ G, pole G = q := by
  change reQ q.1 = 0 at hq
  have hu := q.2
  rw [dot_Q, hq, zero_mul, add_zero] at hu
  obtain ⟨G, h⟩ := S2.rotate_transitive ⟨e3, e3_dot⟩ ⟨imQ q.1, hu⟩
  have h' : S3.rotate G *ᵥ e3 = imQ q.1 := congrArg Subtype.val h
  exact ⟨G, Subtype.ext (by rw [pole_val, h', ← hq, packQ_imQ_reQ])⟩

lemma mu_def : mu (pole H) w = dir H e3 ⬝ᵥ w := by
  rw [mu, Ray.frame, mulQ_re, reQ_packQ, zero_mul, zero_sub, imQ_packQ,
    pole_val, imQ_packQ, dir_def, neg_dotProduct, dotProduct_comm]

lemma mu_dir : mu (pole H) (dir H n) = e3 ⬝ᵥ n := by rw [mu_def, dir_dot]

end Wall

section Pole

def U (H : S3) : CM 2 := qmat H.1

lemma unitU (H : S3) : (U H)ᴴ * U H = 1 := uQ H
lemma unitU' (H : S3) : U H * (U H)ᴴ = 1 := uQ' H

lemma pole_mat (H : S3) :
    U (pole H) = -(U H * eps * (U H)ᴴ) := by
  unfold U pole
  rw [S3.val_mul, S3.val_mul, qmat_mulQ, qmat_mulQ, qmat_inv, k_mat, mul_neg, neg_mul]

lemma eps_H : epsᴴ = -eps := by
  rw [← neg_neg eps, ← k_mat, conjTranspose_neg, ← qmat_inv, k_inv,
    show (-kAxis).1 = -kAxis.1 from rfl, qmat_neg]

lemma from_mirror (H : S3) (v : CV 2) :
    (U (pole H))ᴴ *ᵥ U H *ᵥ v = sharp (U H *ᵥ star v) := by
  rw [pole_mat, conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, eps_H,
    conjTranspose_conjTranspose, neg_mul, mul_neg, neg_neg, mulVec_mulVec, mul_assoc,
    mul_assoc, unitU, mul_one, U, sharp_qmat, sharp, star_star, mulVec_mulVec]

end Pole

section Rotation

local notation "P" => Grav.wallQuarter

variable (H : S3) (t : ℝ)

def A := cis (-(t/2)) • ((U H)ᴴ * P)
def B := cis (t/2) • (eps * ((U H)ᴴ * Pᴴ))

lemma unitA : (A H t)ᴴ * A H t = 1 := by
  rw [A, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    conj_cis, ← cis_add, neg_add_cancel, cis_zero, one_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, mul_assoc, ← mul_assoc (U H), unitU', one_mul, asP, uQ]

lemma unitB : (B H t)ᴴ * B H t = 1 := by
  rw [B, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    conj_cis, ← cis_add, neg_add_cancel, cis_zero, one_smul, conjTranspose_mul,
    mul_assoc, ← mul_assoc (epsᴴ), eps_H, neg_mul, eps_mul_eps, neg_neg, one_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    mul_assoc, ← mul_assoc (U H), unitU', one_mul, asP, uQ']

lemma star_eps (v : CV 2) : star (eps *ᵥ v) = sharp v := by
  rw [star_mulVec, ← mulVec_transpose, eps_H, transpose_neg, transpose_eps, neg_neg, sharp]

lemma star_B (v : CV 2) : star (B H t *ᵥ v) = A H t *ᵥ star v := by
  rw [B, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, star_smul, Complex.star_def, conj_cis,
    star_eps, U, asP, sharp_adj, sharp_adj, sharp, mulVec_mulVec, ← P_sq, asP,
    mulVec_mulVec, mul_assoc, ← mul_assoc (qmat quarter.1)ᴴ, uQ, one_mul, A, smul_mulVec]
  rfl

lemma through_A (v : CV 2) :
    A H t *ᵥ v = cis (-(t/2)) • ((U H)ᴴ *ᵥ P *ᵥ v) := by
  rw [A, smul_mulVec, mulVec_mulVec]

lemma through_B (v : CV 2) :
    B H t *ᵥ v = -(cis (t/2) • ((U H)ᴴ *ᵥ U (pole H) *ᵥ Pᴴ *ᵥ v)) := by
  rw [B, smul_mulVec, pole_mat, mulVec_mulVec, mul_neg, ← mul_assoc (U H)ᴴ (U H * eps),
    ← mul_assoc (U H)ᴴ, unitU, one_mul, neg_mulVec, smul_neg, neg_neg, mulVec_mulVec, mul_assoc]

def wind : Tw → Tw := Grav.rotPhase (A H t) (B H t)

lemma label_crossX (Z W : Tw) :
    I * crossX Z W = star (Grav.labelV Z) ⬝ᵥ Grav.labelV W -
      star (Grav.labelW Z) ⬝ᵥ Grav.labelW W := by
  have h : (Pᴴ)ᴴ * Pᴴ = 1 := by rw [conjTranspose_conjTranspose, asP, uQ']
  rw [← icross, left, left, asP, dot_u _ _ (uQ quarter), right, right, dot_u _ _ h]; rfl

lemma label_crossY (Z W : Tw) :
    I * crossY Z W = Grav.labelW Z ⬝ᵥ Grav.labelV W - Grav.labelW W ⬝ᵥ Grav.labelV Z := by
  rw [dotProduct_comm (Grav.labelW W)]
  simp only [crossY, Grav.labelW, Grav.labelV, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, add_dotProduct, dotProduct_add, smul_eq_mul]
  ring

variable [OscAPI]

lemma labelV_wind (Z : Tw) : Grav.labelV (wind H t Z) = A H t *ᵥ Grav.labelV Z :=
  Grav.labelV_center ..

lemma labelW_wind (Z : Tw) : Grav.labelW (wind H t Z) = B H t *ᵥ Grav.labelW Z :=
  Grav.labelW_center ..

lemma crossX_wind (Z W : Tw) : crossX (wind H t Z) (wind H t W) = crossX Z W := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [label_crossX, label_crossX, labelV_wind, labelV_wind, labelW_wind, labelW_wind,
    dot_u _ _ (unitA H t), dot_u _ _ (unitB H t)]

lemma crossY_wind (Z W : Tw) : crossY (wind H t Z) (wind H t W) = crossY Z W := by
  have h (v u : CV 2) : (B H t *ᵥ v) ⬝ᵥ A H t *ᵥ u = v ⬝ᵥ u := by
    rw [← star_star (B H t *ᵥ v), star_B, dot_u _ _ (unitA H t), star_star]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [label_crossY, label_crossY, labelW_wind, labelW_wind, labelV_wind, labelV_wind, h, h]

lemma symbol_wind (Z W : Tw) : symbol (wind H t Z) (wind H t W) = symbol Z W := by
  simp only [symbol, crossX_wind, crossY_wind]

/-- At incidence, rotated twistor is purely momentum. -/
lemma pure {Z : Tw} {n : V 3} (h : OnRay Z t (pole H, dir H n)) :
    ∃ ξ, wind H t Z = (0, ξ) ∧ N (asSpin ξ) = (-4 : ℝ) • n := by
  have hv : Grav.labelV (wind H t Z) = cis (-(t/2)) • ((U H)ᴴ *ᵥ left Z) :=
    (labelV_wind H t Z).trans (through_A ..)
  have hw : Grav.labelW (wind H t Z) = -Grav.labelV (wind H t Z) := by
    have hsync : U (pole H) *ᵥ Pᴴ *ᵥ Grav.labelW Z = cis (-t) • left Z := by
      have hz := sync h
      exact hz
    rw [labelW_wind, through_B, hsync, mulVec_smul, smul_smul, ← cis_add,
      show t/2 + -t = -(t/2) by ring, hv]
  have hm : N (left Z) = dir H n := h.mom
  have hn : N (Grav.labelV (wind H t Z)) = -n := by
    rw [hv, N_cis, U, ← qmat_inv, rotate_N, hm, dir_def, mulVec_neg, mulVec_mulVec,
      ← S3.rotate_mul, inv_mul_cancel, S3.rotate_one, one_mulVec]
  have h0 : asReal 0 = 0 := map_zero asSpinCLE.symm
  generalize wind H t Z = W at *
  rw [← Grav.center_label W, hw, Grav.center, add_neg_cancel, h0]
  refine ⟨_, rfl, ?_⟩
  rw [asSpin_asReal, sub_neg_eq_add, ← two_smul ℂ, smul_smul, N_smul, hn, smul_neg, neg_smul]
  norm_num

end Rotation

section Horizon

variable (H : S3) (t : ℝ)

/-- State in the apex frame. -/
def rotate (a : GravOsc) : GravOsc := cis (-t) • Grav.rotate (A H t) (B H t) a

lemma rotate_smul (c : ℂ) (a : GravOsc) : rotate H t (c • a) = c • rotate H t a := by
  rw [rotate, Grav.rotate_smul, smul_comm]; rfl

variable [OscAPI]

lemma state_rotate {a : GravOsc} (ha : Grav.State a) : Grav.State (rotate H t a) := by
  have h := Grav.state_rotate (unitA H t) (unitB H t) ha
  refine ⟨h.rapid.smul _, fun θ z => ?_⟩
  rw [rotate, Pi.smul_apply, h.chiral, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

variable [SchAPI]

lemma rapOp_rotate : RapOp (rotate H t) :=
  (rapOp_post (cis (-t) • ContinuousLinearMap.id ℝ ℂ)).comp
    (Grav.rapOp_rotate (unitA H t) (unitB H t))

lemma expect_wind [SymbolAPI] (Z : Tw) {a : GravOsc} (ha : Rapid a) :
    expect (wind H t Z) (rotate H t a) (rotate H t a) = expect Z a a := by
  have hr := (Grav.rapOp_rotate (unitA H t) (unitB H t)).rapid ha
  rw [rotate, expect_smul _ hr (hr.smul _), expect_smul_right _ hr hr, ← mul_assoc,
    conj_cis, ← cis_add, add_neg_cancel, cis_zero, one_mul]
  have hm : PhaseRotation (wind H t) := Grav.rotation_rotPhase (unitA H t) (unitB H t)
  rw [expect, ← hm.integral]
  simp only [symbol_wind]
  simp only [wind, Grav.wigner_rotate (unitA H t) (unitB H t) ha ha, expect]

end Horizon

/-- Momentum marginal density with symbol. -/
def weight (a : GravOsc) (ξ z : V 4) := ‖a z‖^2 * symbol (0, ξ) (z, 0)

lemma horizon_re [SymbolAPI] {a : GravOsc} (ha : Rapid a) (ξ : V 4) :
    Integrable (weight a ξ) ∧ (expect (0, ξ) a a).re = ∫ z, weight a ξ z := by
  have hi := integrable_horizon_mul ξ ha ha
  have he : weight a ξ = (fun z => (conj (a z) * a z * (symbol (0, ξ) (z, 0) : ℂ)).re) := by
    funext z
    rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, weight]
  rw [he, horizon ξ ha ha]
  exact ⟨hi.re, (integral_re hi).symm⟩

/-! ## Polarization axes and beam geometry -/

section Axes

variable (H : S3) (d : CV 2)

/-- Chord direction. -/
def k := dir H (N d)

/-- Transported complex null polarization. -/
def axis (s : ℝ) := cis (-s) • star (spinOne (U H *ᵥ d))

def loc (s : ℝ) := path (pole H) (k H d) s

lemma k_eq : k H d = -N (U H *ᵥ d) := by rw [U, rotate_N, k, dir_def]

lemma k_unit {d : CV 2} (hd : E d = 1) : k H d ⬝ᵥ k H d = 1 := by
  rw [k, dir_dot, dot_N, hd, one_pow]

lemma E_star : E (star d) = E d := by
  apply Complex.ofReal_injective
  rw [← dot_E, ← dot_E, star_star, dotProduct_comm]

lemma k_mirror : -(S3.rotate (pole H)⁻¹ *ᵥ k H d) = k H (star d) := by
  rw [k_eq, mulVec_neg, neg_neg, ← rotate_N, qmat_inv]
  change N ((U (pole H))ᴴ *ᵥ _) = _
  rw [from_mirror, N_sharp, k_eq]

lemma pole_neg : -(pole H)⁻¹.1 = (pole H).1 := by
  rw [S3.val_inv, pole_val, conjQ, imQ_packQ, reQ_packQ, ← packQ_neg, neg_neg, neg_zero]

/-- The step along the chord as a quaternion. -/
def step (s : ℝ) := S3.polar s (sph.toSph (k H d))

lemma loc_mul (s : ℝ) : loc H d s = step H d s * pole H := rfl

variable {d} (hd : E d = 1) (s : ℝ)
include hd

lemma step_val : (step H d s).1 = packQ (Real.sin s • k H d) (Real.cos s) := by
  have h : rad (k H d) • (sph.toSph (k H d)).1 = k H d := sph.rad_smul_incl_toSph _
  rw [rad, k_unit H hd, Real.sqrt_one, one_smul] at h
  rw [step, S3.polar]; simp only [h]

lemma step_inv : (step H d s)⁻¹.1 = packQ (-(Real.sin s • k H d)) (Real.cos s) := by
  rw [S3.val_inv, step_val H hd, conjQ, imQ_packQ, reQ_packQ]

lemma step_mirror :
    step H (star d) s = (pole H)⁻¹ * (step H d s)⁻¹ * pole H := by
  apply Subtype.ext
  rw [step_val H ((E_star d).trans hd), S3.val_mul, S3.val_mul, step_inv H hd]
  rw [← k_mirror, smul_neg, ← mulVec_smul, ← mulVec_neg, ← S3.adj_packQ, S3.adj, inv_inv]

lemma loc_mirror : S3.mirror (loc H d s) = loc H (star d) s := by
  have h : (loc H d s)⁻¹ = step H (star d) s * (pole H)⁻¹ := by
    rw [step_mirror H hd, mul_inv_cancel_right, loc_mul, _root_.mul_inv_rev]
  rw [S3.mirror, h, loc_mul]
  apply Subtype.ext
  change -mulQ _ _ = mulQ _ _
  rw [← mulQ_neg, pole_neg]

/-- Negative step in spin representation. -/
lemma propagator (v : CV 2) :
    (U (step H d s))ᴴ *ᵥ U H *ᵥ v =
      U H *ᵥ (cis s • v - (2 * I * Real.sin s * (star d ⬝ᵥ v)) • d) := by
  have psigma_neg (x : V 3) : psigma (-x) = -psigma x := by
    rw [← neg_one_smul ℝ x, psigma_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  have hp : psigma (k H d) * (U H) = -(U H * psigma (N d)) := by
    rw [k, dir_def, psigma_neg, psigma_rotate, U, neg_mul, mul_assoc, uQ, mul_one]
  rw [U, ← qmat_inv, step_inv H hd, qmat, reQ_packQ, imQ_packQ, psigma_neg, psigma_smul,
    sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, neg_mulVec, smul_mulVec, mulVec_mulVec,
    hp, neg_mulVec, ← mulVec_mulVec, sigma_N]
  rw [hd, Complex.ofReal_one, one_smul, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, one_mulVec, cis_def]
  simp only [mulVec_sub, mulVec_smul]
  module

lemma loc_d :
    U (loc H d s)⁻¹ *ᵥ U H *ᵥ d = cis (-s) • sharp (U H *ᵥ star d) := by
  have hp := propagator H hd s d
  rw [dot_E, hd, Complex.ofReal_one, mul_one, ← sub_smul, mulVec_smul,
    show cis s - 2 * I * Real.sin s = cis (-s) by rw [cis_def, cis_neg_def]; ring] at hp
  rw [loc_mul, U, qmat_inv, S3.val_mul, qmat_mulQ, conjTranspose_mul, ← mulVec_mulVec]
  change (U (pole H))ᴴ *ᵥ (U (step H d s))ᴴ *ᵥ _ = _
  rw [hp, mulVec_smul, from_mirror]

omit hd in
lemma spin_sharp (z : CV 2) : spinOne (sharp z) = -star (spinOne z) := by
  rw [spinOne_eq, spinOne_eq, sharp, eps_mulVec, arr2_0, arr2_1]
  apply ext3 <;> simp <;> ring

omit hd in
lemma rot_star (q : S3) (v : CV 3) : rot3 q *ᵥ star v = star (rot3 q *ᵥ v) := by
  rw [star_mulVec, ← mulVec_transpose, rot3_conjTranspose, transpose_transpose]

lemma axis_mirror :
    (-rot3 (loc H d s)⁻¹) *ᵥ axis H d s = star (axis H (star d) s) := by
  rw [axis, neg_mulVec, mulVec_smul, rot_star, ← spinOne_qmat]
  change -(cis (-s) • star (spinOne (U (loc H d s)⁻¹ *ᵥ _))) = _
  rw [loc_d H hd, spinOne_smul, spin_sharp, star_smul, star_neg, star_star, axis, star_smul,
    star_star, smul_smul, smul_neg, neg_neg]
  rw [star_pow, sq, Complex.star_def, conj_cis, ← mul_assoc, ← cis_add, add_neg_cancel,
    cis_zero, one_mul]

end Axes

/-! ## Field component on a beam -/

def readAxis (v : CV 3) (f : CM 3) : ℂ := v ⬝ᵥ f *ᵥ v

def sample (H : S3) (t : ℝ) (d : CV 2) (s : ℝ) (f : ESU → CM 3) :=
  readAxis (axis H d s) (f (t+s, loc H d s))

/-- The exponent from Gaussian integration. -/
def X (d v w : CV 2) (s : ℝ) :=
  -(star w ⬝ᵥ v) + (star w ⬝ᵥ d) * ((2*I * Real.sin s * cis (-s)) * (star d ⬝ᵥ v))

section Beam

local notation "P" => Grav.wallQuarter
variable (H : S3) (t : ℝ) (v w : CV 2)

lemma back_A : P *ᵥ v = cis (t/2) • (U H *ᵥ A H t *ᵥ v) := by
  rw [through_A, mulVec_smul, smul_smul, ← cis_add, add_neg_cancel, cis_zero, one_smul,
    mulVec_mulVec, unitU', one_mulVec]

lemma back_B : U (pole H) *ᵥ Pᴴ *ᵥ w = -(cis (-(t/2)) • (U H *ᵥ B H t *ᵥ w)) := by
  rw [through_B, mulVec_neg, smul_neg, neg_neg, mulVec_smul, smul_smul, ← cis_add,
    neg_add_cancel, cis_zero, one_smul, mulVec_mulVec, mulVec_mulVec, unitU', one_mulVec]

lemma phase {d : CV 2} (hd : E d = 1) (s : ℝ) :
    Complex.exp (-I * (t+s : ℝ)) *
      (star (Pᴴ *ᵥ w) ⬝ᵥ (U (loc H d s))ᴴ *ᵥ P *ᵥ v) =
    X d (A H t *ᵥ v) (B H t *ᵥ w) s := by
  have hm : U (loc H d s) = U (step H d s) * U (pole H) := by
    rw [loc_mul, U, S3.val_mul, qmat_mulQ]; rfl
  rw [Inc.exp_neg, hm, conjTranspose_mul, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    back_B H t, back_A H t, mulVec_smul, propagator H hd, star_neg, star_smul,
    Complex.star_def, conj_cis, neg_neg, neg_dotProduct, mul_neg, smul_dotProduct,
    dotProduct_smul, dot_u _ _ (unitU H), smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_assoc, ← cis_add, ← cis_add, show -(t+s)+t/2+t/2 = -s by ring, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc,
    ← cis_add, neg_add_cancel, cis_zero, X]
  ring

lemma axis_dot (d : CV 2) (s : ℝ) :
    axis H d s ⬝ᵥ spinOne (P *ᵥ v) =
      2 * cis (-s+t) * (star d ⬝ᵥ A H t *ᵥ v)^2 := by
  rw [axis, smul_dotProduct, star_dot_spinOne, back_A H t, dotProduct_smul,
    dot_u _ _ (unitU H), smul_eq_mul, smul_eq_mul, mul_pow, sq, ← cis_add, add_halves,
    cis_add]
  ring

lemma read_pol (x : CV 3) (z : ℂ) :
    readAxis x (z • pol v) = z * (x ⬝ᵥ spinOne v)^2 := by
  rw [readAxis, smul_mulVec, show pol v = vecMulVec (spinOne v) (spinOne v) from rfl,
    vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm, sq]

lemma sample_beam {d : CV 2} (hd : E d = 1) (s : ℝ) :
    sample H t d s (Grav.beamField v w) =
      32 * (π : ℂ)^2 * cis (-t) * cis (-s)^5 * (star d ⬝ᵥ A H t *ᵥ v)^4 *
        Complex.exp (X d (A H t *ᵥ v) (B H t *ᵥ w) s) := by
  have hx := phase H t v w hd s
  rw [U] at hx
  have h : Complex.exp (-3 * I * (t+s : ℝ)) = cis (-3*(t+s)) := by
    rw [cis, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 1
    ring
  rw [sample, Grav.beamField, read_pol, axis_dot H t, hx, Complex.exp_add, h]
  have hh : cis (-t) * cis (-s)^5 = cis (-3*(t+s)) * cis (-s+t)^2 := by
    simp only [cis, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [mul_assoc _ (cis (-t)), hh]
  ring

end Beam

/-! ## Electric and magnetic parts give the tidal component -/

section Biv

/-- Complex vector with real part `e` and imaginary part along `w × e`. -/
def blade (w e : V 3) : CV 3 := fun i => ⟨e i, cross3 w e i⟩

def bvTest (w f : V 3) (b : Fin 4 → Fin 4 → ℝ) :=
  ∑ i, ∑ j, vecT 0 f i * vecT 1 w j * b i j

lemma bv_neg (w f : V 3) (b : Fin 4 → Fin 4 → ℝ) :
    bvTest w f (fun i j => -b i j) = -bvTest w f b := by
  simp only [bvTest, mul_neg, Finset.sum_neg_distrib]

lemma bv_zero (w f : V 3) : bvTest w f (fun _ _ => 0) = 0 := by simp [bvTest]

lemma bv_comm (w f : V 3) (a b : Fin 3 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    bvTest w f (fun k l =>
      WCart.biv (fun p => a p k l) (fun p => b p k l) i j) =
    WCart.biv (fun p => bvTest w f (a p)) (fun p => bvTest w f (b p)) i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [WCart.biv, Fin.cases_zero, Fin.cases_succ, bv_zero, bv_neg]
  rename_i i j
  by_cases h : j = WCart.fstC i
  · simp only [ite_eq_left h]
  simp only [ite_eq_right h]
  by_cases h' : j = WCart.sndC i
  · simp only [ite_eq_left h', bv_neg]
  · simp only [ite_eq_right h', bv_zero]

lemma bv_real (w f a b : V 3) :
    bvTest w f (WCart.biv a b) = -(a ⬝ᵥ f + b ⬝ᵥ cross3 w f) := by
  simp only [bvTest, Fin.sum_univ_succ (n := 3), vecT_zero, vecT_succ,
    zero_mul, Finset.sum_const_zero, zero_add, WCart.biv, Fin.cases_succ, Fin.cases_zero,
    dotProduct, cross3]
  simp [Fin.sum_univ_three]
  rarith

lemma bv_re (w f : V 3) (z : CV 3) :
    bvTest w f (WCart.biv (fun i => (z i).re) (fun i => -(z i).im)) =
    -(z ⬝ᵥ blade w f).re := by
  rw [bv_real]
  simp only [dotProduct, Complex.re_sum, Complex.mul_re, blade,
    neg_mul, sub_eq_add_neg, Finset.sum_add_distrib]

lemma bv_im (w f : V 3) (z : CV 3) :
    bvTest w f (WCart.biv (fun i => -(z i).im) (fun i => -(z i).re)) =
    (z ⬝ᵥ blade w f).im := by
  rw [bv_real]
  simp only [dotProduct, Complex.im_sum, Complex.mul_im, blade,
    neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

lemma test_test (W : WCart.R4 ℝ) (w e f : V 3) :
    evaluate W (vecT 0 e) (vecT 1 w) (vecT 0 f) (vecT 1 w) =
      bvTest w e (fun i j => bvTest w f (W i j)) := by
  simp only [bvTest, evaluate, Finset.mul_sum, mul_assoc]

lemma test_pack (C : CM 3) (w e f : V 3) :
    evaluate (WCart.pack (C.map Complex.re) (-C.map Complex.im))
      (vecT 0 e) (vecT 1 w) (vecT 0 f) (vecT 1 w) =
      (blade w e ⬝ᵥ C *ᵥ blade w f).re := by
  let x := -(C *ᵥ blade w f)
  have phr : (blade w e ⬝ᵥ C *ᵥ blade w f).re = -(x ⬝ᵥ blade w e).re := by
    dsimp only [x]; rw [neg_dotProduct, Complex.neg_re, neg_neg, dotProduct_comm]
  rw [test_test, phr, ← bv_re]
  congr 1
  funext i j
  refine (bv_comm w f (fun p => WCart.biv (fun l => (C p l).re) (fun l => -(C p l).im))
    (fun p => WCart.biv (fun l => -(C p l).im) (fun l => -(C p l).re)) i j).trans ?_
  simp only [bv_re, bv_im, x, Pi.neg_apply, Complex.neg_re, Complex.neg_im, neg_neg]
  rfl

end Biv

section Screen

def first (z : CV 2) : V 3 := fun i => (spinOne z i).re

lemma perp_first (z : CV 2) : (-N z) ⬝ᵥ first z = 0 := by
  have h := congrArg Complex.re (spinOne_transverse z)
  simp only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
  have hp : space (nullVec z) ⬝ᵥ first z = 0 := h
  rw [neg_dotProduct, N, smul_dotProduct, hp, smul_zero, neg_zero]

lemma unit_first {z : CV 2} (hz : E z = 1) : first z ⬝ᵥ first z = 1 := by
  have h := star_dot_spinOne z z
  rw [dot_E, hz, Complex.ofReal_one, one_pow, mul_one] at h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.re (spinOne_null z)
  simp only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.zero_re, Pi.star_apply,
    Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Complex.re_ofNat] at h₁ h₂
  unfold first dotProduct
  rarith [h₁, h₂]

lemma cross_re (w : V 3) (v : CV 3) (i : Fin 3) :
    (cross3 (fun j => (w j : ℂ)) v i).re = cross3 w (fun j => (v j).re) i := by
  fin_cases i <;> simp [cross3]

lemma blade_first {z : CV 2} (hz : E z = 1) :
    blade (-N z) (first z) = star (spinOne z) := by
  funext i
  rw [Pi.star_apply, Complex.star_def]
  refine Complex.ext (by rw [Complex.conj_re]; rfl) ?_
  rw [Complex.conj_im]
  have h := congrArg Complex.im (congrFun (spinOne_cross z) i)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, Complex.mul_I_im, cross_re, Pi.smul_apply,
    smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
  change cross3 (-N z) (first z) i = _
  unfold first
  rw [neg_cross3, N, smul_cross3, Pi.neg_apply, Pi.smul_apply, h, smul_eq_mul,
    ← mul_assoc, show 2 * _ = (1:ℝ) from hz, one_mul]

lemma cross_cross {w f : V 3} (hw : w ⬝ᵥ w = 1) (hf : w ⬝ᵥ f = 0) :
    cross3 w (cross3 w f) = -f := by
  rw [cross3_cross3, hf, hw, zero_smul, one_smul, zero_sub]

lemma blade_cross {w f : V 3} (hw : w ⬝ᵥ w = 1) (hf : w ⬝ᵥ f = 0) :
    blade w (cross3 w f) = (-I) • blade w f := by
  funext i
  rw [Pi.smul_apply, blade, blade, cross_cross hw hf, smul_eq_mul]
  apply Complex.ext <;> simp

lemma screen_pair {w f : V 3} (hw : w ⬝ᵥ w = 1) (hf : w ⬝ᵥ f = 0) (he : f ⬝ᵥ f = 1) :
    Pair w (arr2 f (cross3 w f)) := by
  have hg : cross3 w f ⬝ᵥ f = 0 := by rw [cross3_dot, cross3_self, dotProduct_zero]
  have hh : cross3 w f ⬝ᵥ cross3 w f = 1 := by
    rw [cross3_dot, cross3_cross3, he, dotProduct_comm f w, hf, one_smul, zero_smul,
      sub_zero, hw]
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i
    · exact hf
    · change w ⬝ᵥ cross3 w f = 0
      rw [← cross3_dot, cross3_self, zero_dotProduct]
  · fin_cases i <;> fin_cases j
    · exact he
    · rw [dotProduct_comm]; exact hg
    · exact hg
    · exact hh

variable (H : S3) (d : CV 2)

/-- Screen basis fixing the dyad. -/
def frame :=
  let f := first (U H *ᵥ d)
  arr2 f (cross3 (k H d) f)

def row := arr2 (1 : ℂ) (-I)

variable {d} (hd : E d = 1)
include hd

lemma frame_pair : Pair (k H d) (frame H d) := by
  have hv : E (U H *ᵥ d) = 1 := (uE d H).trans hd
  exact screen_pair (k_unit H hd) (by rw [k_eq, perp_first]) (unit_first hv)

lemma blade_frame (i : Fin 2) :
    blade (k H d) (frame H d i) = row i • star (spinOne (U H *ᵥ d)) := by
  have hv : E (U H *ᵥ d) = 1 := (uE d H).trans hd
  have h : blade (k H d) (first (U H *ᵥ d)) = star (spinOne (U H *ᵥ d)) := by
    rw [k_eq, blade_first hv]
  fin_cases i
  · simpa [frame, row] using h
  · change blade (k H d) (cross3 _ _) = (-I) • _
    rw [blade_cross (k_unit H hd) (by rw [k_eq, perp_first]), h]

lemma axes_val (s : ℝ) (f : V 3) :
    axes (pole H) (k H d) s f =
      Real.cos s • f + Real.sin s • cross3 (k H d) f := by
  have hs : mulQ (pole H).1 (conjQ (path (pole H) (k H d) s).1) = (step H d s)⁻¹.1 :=
    congrArg Subtype.val (show pole H * (step H d s * pole H)⁻¹ = _ by
      rw [_root_.mul_inv_rev, mul_inv_cancel_left])
  rw [axes, Ray.coframe, (path _ _ _).2, inv_one, one_smul, Ray.frame, mulQ_assoc, hs,
    step_inv H hd, mulQ_im, reQ_packQ, imQ_packQ, reQ_packQ, imQ_packQ, zero_smul, zero_add,
    cross3_neg, ← cross3_swap, smul_cross3]

lemma blade_axes (s : ℝ) (i : Fin 2) :
    blade (k H d) (axes (pole H) (k H d) s (frame H d i)) = row i • axis H d s := by
  rw [axis, smul_comm (row i), ← blade_frame H hd, axes_val H hd]
  funext j
  rw [Pi.smul_apply, blade, blade, cross3_add, cross3_smul, cross3_smul,
    cross_cross (k_unit H hd) ((frame_pair H hd).perp i), cis_neg_def, smul_eq_mul]
  generalize Real.cos s = c; generalize Real.sin s = b
  apply Complex.ext <;> simp

end Screen

open scoped Matrix.Norms.Elementwise

/-- Screen traceless matrix encoded by the first row. -/
def rows : ℂ →L[ℝ] Mat 2 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => Matrix.of fun i j => (row i * (row j * z)).re
    map_add' := by
      intro x y
      ext i j
      rw [Matrix.add_apply, of_apply, of_apply, of_apply, mul_add, mul_add, Complex.add_re]
    map_smul' := by
      intro r x
      ext i j
      rw [RingHom.id_apply, Matrix.smul_apply, of_apply, of_apply, mul_smul_comm,
        mul_smul_comm, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
  }

lemma rows_entry (z : ℂ) (i j : Fin 2) : rows z i j = (row i * (row j * z)).re := rfl

lemma trace_rows (z : ℂ) : (rows z * rows z).trace = 2 * ‖z‖^2 := by
  simp [trace, mul_apply, Fin.sum_univ_two, rows_entry, row,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rarith

lemma read_conj (v : CV 3) (C : CM 3) :
    conj (readAxis v C) = readAxis (star v) (C.map conj) := by
  change star (v ⬝ᵥ C *ᵥ v) = _
  have h := star_dotProduct v (star (C *ᵥ v))
  rw [star_star, dotProduct_comm (C *ᵥ v)] at h
  rw [← h, star_mulVec, ← mulVec_transpose]
  rfl

lemma read_through (v : CV 3) (R C : CM 3) :
    readAxis v (Rᵀ * C * R) = readAxis (R *ᵥ v) C := by
  unfold readAxis
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma mirror_form (q : S3) (C : CM 3) :
    TT.mirrorPoint q C = (-rot3 q⁻¹)ᵀ * C * (-rot3 q⁻¹) := by
  have h : (Reflection.rot q).map Complex.ofReal = -rot3 q⁻¹ := by
    change (-S3.rotate q⁻¹).map _ = _
    ext i j
    simp [rot3]
  rw [TT.mirrorPoint, h]

section Samples

variable (H : S3) (a : GravOsc) (t : ℝ) {d : CV 2} (hd : E d = 1) (s : ℝ)

/-- Positive-frequency contribution. -/
def plus (d : CV 2) (s : ℝ) := sample H t d s (graviton a)

include hd

lemma sample_polar :
    sample H t d s (Grav.polar a a) =
      plus H a t d s + conj (plus H a t (star d) s) := by
  have hm : ESU.mirror (t+s, loc H d s) = (t+s, loc H (star d) s) :=
    Prod.ext rfl (loc_mirror H hd s)
  have hm' : (-rot3 (loc H d s)⁻¹) *ᵥ star (axis H d s) = axis H (star d) s := by
    rw [neg_mulVec, rot_star, ← star_neg, ← neg_mulVec, axis_mirror H hd, star_star]
  rw [sample, Grav.polar, TT.flip, hm, readAxis, add_mulVec, dotProduct_add]
  congr 1
  rw [← readAxis, ← star_star (axis H d s), ← read_conj, mirror_form, read_through, hm']
  rfl

/-- The source's tidal input on this chord. -/
lemma tide :
    tidal a t (pole H) (k H d) (frame H d) s =
    (mu (pole H) (k H d) * Real.sin s) • rows (plus H a t d s + conj (plus H a t (star d) s)) := by
  rw [tidal, ← sample_polar H a t hd s]
  congr 1
  apply Matrix.ext
  intro i j
  rw [of_apply, color, test_pack, blade_axes H hd, blade_axes H hd, mulVec_smul,
    smul_dotProduct, dotProduct_smul, rows_entry]
  rfl

end Samples

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console
