module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
-- Private import with bodies to allow reducing complex products in vring.
import all Mathlib.Basic.Complex.Basic

/-! # Structure equations of spin forms -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.VRing

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

variable {m : ℕ∞ω} {u : Q} {c : ℂ}

lemma contDiffAt_vertForm (hu : u ≠ 0) : ContDiffAt ℝ m vertForm u := by
  have hq := contDiff_qsq.contDiffAt.fun_inv (qsq_pos hu).ne' (n := m)
  have h₁ := Complex.conjCLE.contDiff.contDiffAt.comp u (contDiffAt_fst (n := m))
  have h₂ := Complex.conjCLE.contDiff.contDiffAt.comp u (contDiffAt_snd (n := m))
  exact hq.smul ((h₁.smul (contDiffAt_const (c := coordOne))).add
    (h₂.smul (contDiffAt_const (c := coordTwo))))

lemma contDiffAt_zForm (hu : u ≠ 0) : ContDiffAt ℝ m zForm u := by
  have hq := contDiff_qsq.contDiffAt.fun_inv (qsq_pos hu).ne' (n := m)
  exact ((contDiffAt_const (c := √2)).mul hq).smul
    ((contDiffAt_fst.smul (contDiffAt_const (c := coordTwo))).sub
      (contDiffAt_snd.smul (contDiffAt_const (c := coordOne))))

lemma contDiffAt_aForm (hu : u ≠ 0) : ContDiffAt ℝ m aForm u := by
  exact (contDiffAt_const (c := -I)).smul
    ((contDiffAt_const (c := Complex.ofRealCLM.comp Complex.imCLM)).clm_comp
      (contDiffAt_vertForm hu))

lemma spin_sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'

lemma vertForm_eq (u v : Q) :
    vertForm u v = (conj u.1 * v.1 + conj u.2 * v.2) / Complex.ofReal (qsq u) := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv]
  rfl

lemma zForm_eq (u v : Q) :
    zForm u v = (Real.sqrt 2 : ℂ) * (u.1 * v.2 - u.2 * v.1) / Complex.ofReal (qsq u) := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv]
  apply spin_cext
  vring

lemma aForm_eq (u v : Q) : aForm u v = -I * (vertForm u v).im := rfl

lemma conj_aForm (u v : Q) : conj (aForm u v) = -aForm u v := by simp [aForm_eq]

lemma vertForm_vertical (hu : u ≠ 0) (a : ℂ) : vertForm u (a • u) = a := by
  apply spin_cext
  vring_mod [qsq_inv_mul hu]

lemma vertForm_horiz (u : Q) (a : ℂ) : vertForm u (a • horiz u) = 0 := by
  apply spin_cext
  vring

lemma zForm_vertical (u : Q) (a : ℂ) : zForm u (a • u) = 0 := by
  apply spin_cext
  vring

lemma zForm_horiz (hu : u ≠ 0) (a : ℂ) : zForm u (a • horiz u) = a / (Real.sqrt 2 : ℂ) := by
  rw [eq_div_iff spin_sqrt_ne]
  apply spin_cext
  vring_mod [qsq_inv_mul hu, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma vert_z_decomp (hu : u ≠ 0) (v : Q) :
    vertForm u v • u + ((Real.sqrt 2 : ℂ) * zForm u v) • horiz u = v := by
  apply spin_qext
  vring_mod [qsq_inv_mul hu, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma fderiv_n_z (hu : u ≠ 0) (v : Q) :
    fderiv ℝ n u v =
      ((Real.sqrt 2 : ℂ) * zForm u v).re • eOne u +
      ((Real.sqrt 2 : ℂ) * zForm u v).im • eTwo u := by
  conv_lhs => rw [← vert_z_decomp hu v]
  rw [map_add, fderiv_n_vertical hu, zero_add, fderiv_n_horiz]

lemma dyad_fderiv_n (hu : u ≠ 0) (v : Q) : dyad u (fderiv ℝ n u v) = zForm u v := by
  rw [fderiv_n_z hu, dyad_add, dyad_smul, dyad_smul, dyad_eOne hu, dyad_eTwo hu,
    Complex.real_smul, Complex.real_smul, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    mul_one, Complex.re_add_im, mul_div_cancel_left₀ _ spin_sqrt_ne]

lemma vertForm_smul (hc : c ≠ 0) (u v : Q) : vertForm (c • u) (c • v) = vertForm u v := by
  rw [vertForm_eq, vertForm_eq, qsq_smul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  have h : conj c * c ≠ 0 := mul_ne_zero (by simpa) hc
  conv_rhs => rw [← mul_div_mul_left _ _ h]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
  ring

lemma zForm_smul (hc : c ≠ 0) (u v : Q) : zForm (c • u) (c • v) = rot c * zForm u v := by
  by_cases hu : u = 0
  · subst u
    simp [zForm_eq]
  rw [← dyad_fderiv_n (smul_ne_zero hc hu), fderiv_n_smul hc, dyad_smul_left hc hu,
    dyad_fderiv_n hu]

lemma aForm_smul (hc : c ≠ 0) (u v : Q) : aForm (c • u) (c • v) = aForm u v := by
  rw [aForm_eq, vertForm_smul hc, aForm_eq]

/-! ### Structure equations -/

private def vertNum (u v : Q) : ℂ :=
  conj u.1 * v.1 + conj u.2 * v.2

private def aNum (u v : Q) : ℂ :=
  -I * (vertNum u v).im

private def zNum (u v : Q) : ℂ :=
  (Real.sqrt 2 : ℂ) * (u.1 * v.2 - u.2 * v.1)

/-- Derivative of a form of type N/q where N is bilinear. -/
private lemma diff_form {F : Q → Q →L[ℝ] ℂ} (hu : u ≠ 0) (hd : DifferentiableAt ℝ F u)
    (N : Q → Q → ℂ) (he : ∀ x w, F x w = (qsq x)⁻¹ • N x w)
    (hp : ∀ (v w : Q) (t : ℝ), N (u + t • v) w = N u w + t • N v w) (v w : Q) :
    fderiv ℝ F u v w = (qsq u)⁻¹ • (N v w - fderiv ℝ qsq u v • F u w) := by
  have h := spin_fderiv_num (hd.clm_apply (differentiableAt_const w)) hu
    (fun x => N x w) (fun x _ => he x w) v (N v w) 0
    (by simpa only [smul_zero, add_zero] using hp v w)
  rw [fderiv_clm_apply hd (differentiableAt_const w)] at h
  simpa using h

lemma d_aForm (hu : u ≠ 0) (v w : Q) :
    fderiv ℝ aForm u v w - fderiv ℝ aForm u w v =
    1/2 * (zForm u v * conj (zForm u w) - zForm u w * conj (zForm u v)) := by
  have hd := (contDiffAt_aForm hu).differentiableAt one_ne_zero
  have h := diff_form hu hd aNum (by intros; apply spin_cext; vring)
    (by intros; apply spin_cext; vring)
  rw [h v w, h w v, fderiv_qsq, fderiv_qsq]
  apply spin_cext
  vring_mod [qsq_inv_mul hu, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma d_zForm (hu : u ≠ 0) (v w : Q) :
    fderiv ℝ zForm u v w - fderiv ℝ zForm u w v =
    -2 * (aForm u v * zForm u w - aForm u w * zForm u v) := by
  have hd := (contDiffAt_zForm hu).differentiableAt one_ne_zero
  have h := diff_form hu hd zNum (by intros; apply spin_cext; vring)
    (by intros; apply spin_cext; vring)
  rw [h v w, h w v, fderiv_qsq, fderiv_qsq]
  apply spin_cext
  vring_mod [qsq_inv_mul hu]

lemma fderiv_horiz_eth (f : Q → ℂ) (u : Q) (a : ℂ) :
    fderiv ℝ f u (((Real.sqrt 2 : ℂ) * a) • horiz u) =
    a * eth f u + conj a * ethBar f u := by
  rw [complex_smul_frame, map_add, map_smul, map_smul, eth, ethBar, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div, eq_div_iff spin_sqrt_ne]
  generalize fderiv ℝ f u (horiz u) = p
  generalize fderiv ℝ f u (I • horiz u) = q
  apply spin_cext
  vring_mod [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma vert_minus_conj (u v : Q) : vertForm u v - conj (vertForm u v) = -2 * aForm u v := by
  rw [aForm_eq]
  generalize vertForm u v = b
  apply spin_cext
  vring

lemma fderiv_spin {f : Q → ℂ} {k : ℤ} (hu : u ≠ 0)
    (h : ∀ c : ℂ, c ≠ 0 → f (c • u) = rot c ^ k * f u)
    (hd : DifferentiableAt ℝ f u) (v : Q) :
    fderiv ℝ f u v + 2 * k * aForm u v * f u =
    zForm u v * eth f u + conj (zForm u v) * ethBar f u := by
  conv_lhs => lhs; rw [← vert_z_decomp hu v]
  rw [map_add, fderiv_vertical h hd, vert_minus_conj, fderiv_horiz_eth]
  ring

lemma d_axial (hu : u ≠ 0) (a : V 3) (v : Q) :
    fderiv ℝ (axial a) u v + 2 * aForm u v * axial a u =
    I * Complex.ofReal (a ⬝ᵥ n u) * zForm u v := by
  have h := fderiv_spin (k := 1) hu (fun c hc => spin_axial a c u hc hu)
    ((contDiffAt_axial hu a).differentiableAt one_ne_zero) v
  rw [eth_axial hu, ethBar_axial hu, mul_zero, add_zero, Int.cast_one, mul_one] at h
  rw [h, mul_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
