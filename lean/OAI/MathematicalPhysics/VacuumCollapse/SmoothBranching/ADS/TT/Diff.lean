module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.D2
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameIntegral
import Mathlib.Tactic.Module

/-!
# Spatial differential identities for symmetric tensors

* Left Laplacian = right Laplacian − 8 curl on STF.
* Smooth STF is TT iff its joint spectrum is supported on the
  extremal gaps. Use the Dirac square of `Echo.Scalar.Dirac`
  and integration by parts, then the triangle rule.
* Cotton projects to this spectrum with a cubic weight, and kills
  symmetric tracefree gradients.

All tensors complexified.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Spin Matrix MeasureTheory Echo.D2
open WCart (xGen fstC sndC)
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "SpaceF" => S3 → CM 3
local notation "VectF" => S3 → CV 3

variable {f g : SpaceF} {m k : ℕ} {u : VectF}

/-! ## The rotation generator -/

lemma x_skew (i : Fin 3) : (xGen i : CM 3)ᵀ = -xGen i := by
  ext j k : 1
  simp only [xGen, transpose_apply, Matrix.neg_apply, of_apply]
  have ne : fstC i ≠ sndC i := by fin_cases i <;> decide
  split_ifs <;> grind

lemma xmul_sparse (i j k : Fin 3) (P : CM 3) :
    ((xGen i : CM 3) * P) j k =
      (if j = sndC i then P (fstC i) k else 0) -
      (if j = fstC i then P (sndC i) k else 0) := by
  rw [mul_apply, sum_rotate i]
  simp [xGen, cycle i, ite_mul, sub_eq_add_neg]
  split <;> simp

lemma act_sparse (i j k : Fin 3) (P : CM 3) :
    crossAction i P j k =
      ((if j = sndC i then P (fstC i) k else 0) - (if j = fstC i then P (sndC i) k else 0)) +
      ((if k = sndC i then P j (fstC i) else 0) - (if k = fstC i then P j (sndC i) else 0)) := by
  rw [crossAction, sub_eq_add_neg, ← mul_neg, ← x_skew,
    Matrix.add_apply, ← transpose_apply (P * _), transpose_mul, transpose_transpose,
    xmul_sparse, xmul_sparse]
  rfl

private lemma cyclic_ext {P Q : CM 3}
    (d : ∀ i, P i i = Q i i)
    (a : ∀ i, P i (fstC i) = Q i (fstC i))
    (b : ∀ i, P i (sndC i) = Q i (sndC i)) : P = Q := by
  ext i j : 1
  have h : j = i ∨ j = fstC i ∨ j = sndC i := by
    fin_cases i <;> fin_cases j <;> decide
  rcases h with rfl|rfl|rfl
  · exact d _
  · exact a _
  · exact b _

lemma symcurl_cross {P : CM 3} {d : Fin 3 → CM 3}
    (h : IsSTF P) (hd : ∀ i, IsSTF (d i)) :
    ∑ i, crossAction i (d i - crossAction i P) = (2 : ℂ) • WCart.symcurl P d := by
  apply cyclic_ext <;> intro i
  all_goals
    rw [sum_rotate i]
    simp only [Matrix.add_apply, Matrix.smul_apply, WCart.symcurl, of_apply, act_sparse,
      Matrix.sub_apply, cycle i, ite_true, ite_false, smul_eq_mul, eliminate i h,
      fun j => eliminate i (hd j)]
    ring

lemma cm_rot3 {k} : Cm S3 k rot3 := S3.rot3_deg.cm

private lemma cross_single (v : V 3) (i j : Fin 3) :
    cross3 (Pi.single i 1) v j =
      (if j = sndC i then v (fstC i) else 0) - (if j = fstC i then v (sndC i) else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [cross3, sndC, fstC]

lemma Q_rot3 (i : Fin 3) (p : S3) :
    Qderiv i rot3 p = (2 : ℂ) • ((xGen i : CM 3) * rot3 p) := by
  ext j k : 1
  let L := (Matrix.entryLinearMap ℝ ℂ j k).toContinuousLinearMap
  have e : Qderiv i rot3 p j k = Complex.ofReal (Qderiv i (fun q => S3.rotate q j k) p) :=
    (frD_clm _ cm_rot3.cmAt L i).symm.trans
      (frD_clm _ (S3.cm_rotate.cmAt.matrix_elem j k) Complex.ofRealCLM i)
  rw [e, Qderiv_rotate_entry, cross_single, Matrix.smul_apply, xmul_sparse]
  simp [rot3, apply_ite Complex.ofReal]

noncomputable def transposeL : CM 3 →L[ℝ] CM 3 :=
  (transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap

lemma Q_rotT (i : Fin 3) (p : S3) :
    Qderiv i (fun q => (rot3 q)ᵀ) p = -(2 : ℂ) • ((rot3 p)ᵀ * xGen i) := by
  have e : Qderiv i (fun q => (rot3 q)ᵀ) p = (Qderiv i rot3 p)ᵀ :=
    frD_clm _ cm_rot3.cmAt transposeL _
  rw [e, Q_rot3, transpose_smul, transpose_mul, x_skew, mul_neg, smul_neg, neg_smul]

private lemma Q_mul {p} (hf : CmAt S3 1 f p) (hg : CmAt S3 1 g p) (i) :
    Qderiv i (fun q => f q * g q) p = Qderiv i f p * g p + f p * Qderiv i g p :=
  frD_bilin hf hg matB i

private lemma twin_mul (f : SpaceF) (p) :
    twin f p = (rot3 p)ᵀ * f p * rot3 p := by
  rw [twin, turn_right, inv_inv, rot3_inv]

noncomputable def spin2 (i : Fin 3) : CM 3 →L[ℝ] CM 3 :=
  (2 : ℝ) • (matB (xGen i) - matB.flip (xGen i))

lemma spin2_eq (i : Fin 3) (A) : spin2 i A = (2 : ℂ) • crossAction i A := by
  change (2 : ℝ) • crossAction i A = _
  simp [two_smul ℝ, two_smul ℂ]

/-- First-order derivative obtained by changing frame, applying a bare
frame derivative to components there, and changing back. -/
def moved (i : Fin 3) (f : SpaceF) (p : S3) : CM 3 :=
  Qderiv i f p - spin2 i (f p)

lemma Q_twin (hf : Cm S3 ∞ f) (i) :
    Qderiv i (twin f) = twin (moved i f) := by
  funext p
  have ht : CmAt S3 1 (fun q => (rot3 q)ᵀ) p := by
    simp only [← rot3_inv]
    exact S3.rot3_deg.inv.cm.cmAt
  have h := (hf p).one
  rw [funext (twin_mul f), Q_mul (mat_cmAt ht h) cm_rot3.cmAt, Q_mul ht h, Q_rotT,
    Q_rot3, twin_mul, moved, spin2_eq, crossAction]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_assoc, neg_mul, neg_smul, smul_sub]
  abel

lemma cm_moved (hf : Cm S3 ∞ f) (i) : Cm S3 ∞ (moved i f) :=
  fun _ => (hf.Qderiv i).cmAt.sub (hf.cmAt.postcomp (spin2 i).contDiff.contDiffAt)

lemma Q_moved (hf : Cm S3 ∞ f) (i j) (p) :
    Qderiv i (moved j f) p = Qderiv i (Qderiv j f) p - spin2 j (Qderiv i f p) :=
  (frD_sub _ (hf.Qderiv j).cmAt.one
    (hf.cmAt.one.postcomp (spin2 j).contDiff.contDiffAt) i).trans
      (congrArg (_ - ·) (frD_clm _ hf.cmAt.one (spin2 j) i))

private lemma moved_sq (hf : Cm S3 ∞ f) (i) (p) :
    moved i (moved i f) p = Qderiv i (Qderiv i f) p -
      (4 : ℂ) • crossAction i (Qderiv i f p - crossAction i (f p)) := by
  rw [moved, Q_moved hf, moved, spin2_eq, spin2_eq, spin2_eq]
  simp only [crossAction, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

lemma left_lap (hf : Cm S3 ∞ f) (p : S3) :
    mirror (S3.lap (mirror f)) p =
      S3.lap f p - (4 : ℂ) • ∑ i, crossAction i (Qderiv i f p - crossAction i (f p)) := by
  rw [mirror_turn, S3.lap, Finset.sum_apply,
    ← sum_Qderiv_Qderiv_mirror ((cm_mirror hf).cmAt.order 2),
    ← funext (twin_eq f)]
  change turnL p _ = _
  rw [map_sum, S3.lap, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Q_twin hf, Q_twin (cm_moved hf i), ← moved_sq hf]
  exact untwin ..

/-! ## Spatial operators -/

abbrev Row (E : Type*) := E × (Fin 3 → E)

section Opr
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f₁ f₂ : S3 → E}

def row (f : S3 → E) (p : S3) : Row E := (f p, fun i => Qderiv i f p)

lemma cm_row (hf : Cm S3 ∞ f₁) : Cm S3 ∞ (row f₁) :=
  hf.prodMk (cm_pi.mpr hf.Qderiv)

lemma row_add (hf : Cm S3 ∞ f₁) (hg : Cm S3 ∞ f₂) (p : S3) :
    row (f₁+f₂) p = row f₁ p + row f₂ p :=
  Prod.ext rfl (funext fun _ => frD_add _ hf.cmAt.one hg.cmAt.one _)

lemma row_smul (hf : Cm S3 ∞ f₁) (z : ℂ) (p : S3) :
    row (z • f₁) p = z • row f₁ p :=
  Prod.ext rfl (funext fun _ => frD_const_smul _ hf.cmAt.one z _)

variable (op : Row E →L[ℂ] F)

lemma cm_op (hf : Cm S3 ∞ f₁) : Cm S3 ∞ (op ∘ row f₁) :=
  (cm_row hf).postcomp (op.restrictScalars ℝ).contDiff

lemma Q_op (hf : Cm S3 ∞ f₁) (i) (p) :
    Qderiv i (op ∘ row f₁) p =
      op (Qderiv i f₁ p, fun j => Qderiv i (Qderiv j f₁) p) := by
  have hs : Cm S3 ∞ (fun p j => Qderiv j f₁ p) := cm_pi.mpr hf.Qderiv
  refine (frD_clm _ (cm_row hf).cmAt.one (op.restrictScalars ℝ) i).trans
    (congrArg op ?_)
  exact (frD_prodMk _ hf.cmAt.one hs.cmAt.one i).trans
    (Prod.ext rfl (funext fun _ => (frD_apply _ hs.cmAt.one _ i).symm))

end Opr

noncomputable def divL : Row (CM 3) →L[ℂ] CV 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WCart.div x.2
      map_add' := fun _ _ => div_add ..
      map_smul' := fun _ _ => div_smul .. }

lemma cm_div (hf : Cm S3 ∞ f) : Cm S3 ∞ (div f) :=
  cm_op divL hf

noncomputable def gradL : Row (CV 3) →L[ℂ] CM 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => G x.2
      map_add' := fun _ _ => G_add ..
      map_smul' := fun _ _ => G_smul .. }

lemma grad_eq (v : VectF) (p : S3) :
    grad v p = G (fun i => Qderiv i v p) := by
  ext i j : 1
  simp [grad, G, Matrix.trace, one_apply]
  ring

lemma cm_grad (hu : Cm S3 ∞ u) : Cm S3 ∞ (grad u) := by
  rw [funext (grad_eq u)]
  exact cm_op gradL hu

lemma stf_grad (v : VectF) (p) : IsSTF (grad v p) := by
  rw [grad_eq]; exact G_stf _

lemma grad_zero : grad 0 = 0 := by
  funext p
  rw [grad_eq, show (fun i => Qderiv i (0 : VectF) p) = 0 from
    funext fun _ => frD_const ..]
  exact G_zero

noncomputable def shiftedL : Row (CM 3) →L[ℂ] CM 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => A x.1 x.2
      map_add' := fun _ _ => A_add ..
      map_smul' := fun _ _ => A_smul .. }

def shifted (f : SpaceF) : SpaceF :=
  curl f - (2 : ℂ) • f

lemma cm_shifted (hf : Cm S3 ∞ f) : Cm S3 ∞ (shifted f) :=
  cm_op shiftedL hf

noncomputable def curlL : Row (CM 3) →L[ℂ] CM 3 :=
  shiftedL + (2 : ℂ) • ContinuousLinearMap.fst ..

lemma curlL_eq (x) : curlL x = WCart.symcurl x.1 x.2 :=
  sub_add_cancel _ _

lemma curl_op (f : SpaceF) : curl f = curlL ∘ row f :=
  funext fun p => (curlL_eq (row f p)).symm

lemma cm_curl (hf : Cm S3 ∞ f) : Cm S3 ∞ (curl f) := by
  rw [curl_op]; exact cm_op _ hf

lemma curl_add (hf : Cm S3 ∞ f) (hg : Cm S3 ∞ g) :
    curl (f+g) = curl f + curl g := by
  funext p
  simp only [curl_op, Pi.add_apply, Function.comp_apply, row_add hf hg, map_add]

lemma curl_smul (hf : Cm S3 ∞ f) (z : ℂ) :
    curl (z • f) = z • curl f := by
  funext p
  simp only [curl_op, Pi.smul_apply, Function.comp_apply, row_smul hf, map_smul]

lemma stf_Q (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (i) (p) :
    IsSTF (Qderiv i f p) := by
  rw [stf_iff, Qderiv, ← frD_clm _ hf.cmAt.one,
    funext (fun p => (stf_iff _).mp (hs p)), frD_const]

lemma stf_shifted (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (p) :
    IsSTF (shifted f p) :=
  A_stf (hs p) (fun i => stf_Q hf hs i p)

lemma stf_curl (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (p) :
    IsSTF (curl f p) := by
  rw [show curl f = shifted f + (2 : ℂ) • f from (sub_add_cancel _ _).symm]
  exact (stf_shifted hf hs p).add ((hs p).smul (2 : ℂ))

lemma curl_lap (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) :
    (8 : ℂ) • curl f = S3.lap f - mirror (S3.lap (mirror f)) := by
  funext p
  rw [Pi.sub_apply, left_lap hf, sub_sub_cancel,
    symcurl_cross (hs p) (fun i => stf_Q hf hs i p), smul_smul,
    show (4:ℂ)*2 = 8 by norm_num]
  rfl

lemma eps_fst_snd (i k : Fin 3) :
    eps3 (fstC i) (sndC i) k = if k = i then 1 else 0 := by
  simp [eps3, cross_single, cycle i]

lemma spJet_Q {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p} {f : S3 → E} (hf : CmAt S3 2 f p) :
    SpJet (fun i => Qderiv i f p) (fun i j => Qderiv i (Qderiv j f) p) := by
  intro i
  rw [Qderiv_bracket hf]
  simp [eps_fst_snd, mul_ite, ite_smul, two_smul ℝ]

lemma shifted_sq (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) :
    shifted (shifted f) - (3 / 2 : ℂ) • grad (div f) = f - S3.lap f := by
  funext p
  rw [Pi.sub_apply, Pi.smul_apply, grad_eq, Pi.sub_apply, S3.lap, Finset.sum_apply]
  let dd i j := Qderiv i (Qderiv j f) p
  have ea : (fun i => Qderiv i (shifted f) p) =
      fun i => A (Qderiv i f p) (dd i) :=
    funext fun i => Q_op shiftedL hf i p
  have ed : (fun i => Qderiv i (div f) p) = fun i => WCart.div (dd i) :=
    funext fun i => Q_op divL hf i p
  change A _ (fun i => Qderiv i (shifted f) p) - _ = _
  rw [ea, ed]
  exact AA (hs p) (fun i => stf_Q hf hs i p)
    (fun i j => stf_Q (hf.Qderiv j) (stf_Q hf hs j) i p) (spJet_Q (hf.cmAt.order 2))

/-! ## Integration by parts -/

private noncomputable def stressB (i : Fin 3) : CM 3 →L[ℝ] CV 3 →L[ℝ] ℂ :=
  blin (LinearMap.mk₂ ℝ (fun A v => star (A i) ⬝ᵥ v)
    (by intro A B v; change star (A i + B i) ⬝ᵥ v = _; rw [star_add, add_dotProduct])
    (by intro r A v; change star (r • A i) ⬝ᵥ v = _; simp)
    (by simp)
    (by simp))

private lemma stressA (d : Fin 3 → CM 3) (v : CV 3) :
    ∑ i, stressB i (d i) v = star (WCart.div d) ⬝ᵥ v := by
  rw [show WCart.div d = ∑ i, d i i from funext fun _ => (Finset.sum_apply ..).symm,
    star_sum, sum_dotProduct]
  rfl

private lemma stressP (M : CM 3) (d : CM 3) :
    ∑ i, stressB i M (d i) = (Mᴴ * d).trace := by
  rw [Matrix.trace]
  simp only [diag_apply, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  rfl

private lemma stressU (u : VectF) (p : S3) {M : CM 3} (h : IsSTF M) :
    ∑ i, stressB i M (Qderiv i u p) = hsB M (grad u p) := by
  let d : CM 3 := of fun i => Qderiv i u p
  change (∑ i, stressB i M (d i)) =
    (Mᴴ * ((2 : ℂ)⁻¹ • (d + dᵀ) - _ • (1 : CM 3))).trace
  have ht : (Mᴴ * dᵀ).trace = (Mᴴ * d).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose,
      show Mᴴᵀ = Mᴴ from (congrArg conjTranspose h.1), trace_mul_comm]
  rw [stressP, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, mul_one,
    trace_sub, trace_smul, trace_smul, trace_conjTranspose, h.2, star_zero, smul_zero,
    trace_add, ht, smul_eq_mul]
  ring

lemma div_ibp (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (hu : Cm S3 ∞ u) :
    ∫ p, star (div f p) ⬝ᵥ u p ∂area3 = -sliceIP f (grad u) := by
  let S i p := stressB i (f p) (u p)
  have hS (i) : Cm S3 ∞ (S i) := fun _ => hf.cmAt.bilin hu.cmAt _
  have h (p) : star (div f p) ⬝ᵥ u p + hsB (f p) (grad u p) = ∑ i, Qderiv i (S i) p := by
    rw [div, ← stressA, ← stressU _ _ (hs _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (frD_bilin hf.cmAt.one hu.cmAt.one (stressB i) i).symm
  rw [ip, eq_neg_iff_add_eq_zero, ← integral_add, funext h, integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_Qderiv_eq_zero (hS i).one i
  · exact fun i _ => S3.ci ((hS i).Qderiv i).continuous
  · exact S3.ci ((cm_div hf).continuous.star.dotProduct hu.continuous)
  · exact S3.ci (cont_hs hf.continuous (cm_grad hu).continuous)

open scoped ComplexOrder in
private lemma dot_detect (hu : Continuous u)
    (h : ∫ p, star (u p) ⬝ᵥ u p ∂area3 = 0) : u = 0 := by
  have hd := S3.ci (μ := area3) (hu.star.dotProduct hu)
  have hn p := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (u p))
  have hae := (integral_eq_zero_iff_of_nonneg (fun p => (hn p).1)
    hd.re).mp ((integral_re hd).trans (congrArg Complex.re h))
  apply (hu.ae_eq_iff_eq area3 continuous_zero).mp
  filter_upwards [hae] with p hp
  exact dotProduct_star_self_eq_zero.mp (Complex.ext hp (hn p).2.symm)

lemma grad_div_eq_zero_iff (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) :
    grad (div f) = 0 ↔ div f = 0 := by
  constructor
  · intro h
    apply dot_detect (cm_div hf).continuous
    rw [div_ibp hf hs (cm_div hf), h, ip_zero, neg_zero]
  · intro h
    rw [h, grad_zero]

lemma IsTT.ip_grad (hf : IsTT f) (hu : Cm S3 ∞ u) :
    sliceIP f (grad u) = 0 := by
  rw [← neg_eq_zero, ← div_ibp hf.smooth hf.stf hu, hf.div_eq]
  simp

/-! ## Spectral calculus -/

lemma cm_lap (hf : Cm S3 ∞ f) : Cm S3 ∞ (S3.lap f) := by
  rw [S3.lap, Finset.sum_fn]
  exact Cm.sum fun i _ => (hf.Qderiv i).Qderiv i

lemma stf_lap (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (p) :
    IsSTF (S3.lap f p) := by
  rw [S3.lap, Finset.sum_apply]
  exact IsSTF.sum fun i _ => stf_Q (hf.Qderiv i) (stf_Q hf hs i) i p

lemma project_zero (m k) : project m k 0 = 0 := by
  rw [project, S3.project_zero, left_zero]

lemma cont_right (hf : Continuous f) (m) : Continuous (S3.project m f) :=
  S3.continuous_project (S3.ci hf) m

lemma project_add (hf : Continuous f) (hg : Continuous g) (m k) :
    project m k (f+g) = project m k f + project m k g := by
  rw [project, S3.project_add (S3.ci hf) (S3.ci hg), leftProject,
    mirror_add, S3.project_add (S3.ci (continuous_mirror (cont_right hf _)))
      (S3.ci (continuous_mirror (cont_right hg _))), mirror_add]
  rfl

lemma project_sub (hf : Continuous f) (hg : Continuous g) (m k) :
    project m k (f-g) = project m k f - project m k g := by
  rw [eq_sub_iff_add_eq, ← project_add (hf.sub hg) hg, sub_add_cancel]

lemma right_smul (hf : Continuous f) (z : ℂ) (m) :
    S3.project m (z • f) = z • S3.project m f :=
  S3.project_clm (S3.ci hf) (z • ContinuousLinearMap.id ℝ _) _

lemma left_smul (hf : Continuous f) (z : ℂ) (k) :
    leftProject k (z • f) = z • leftProject k f := by
  rw [leftProject, mirror_smul, right_smul (continuous_mirror hf), mirror_smul]; rfl

lemma project_smul (hf : Continuous f) (z : ℂ) (m k) :
    project m k (z • f) = z • project m k f := by
  rw [project, right_smul hf, left_smul (cont_right hf _)]; rfl

def eig (m : ℕ) : ℂ := -(m:ℂ)*(m+2)

def κ (m k : ℕ) : ℂ := ((k+1:ℂ)^2 - (m+1:ℂ)^2)/8

lemma right_lap (hf : Cm S3 ∞ f) (m) :
    S3.project m (S3.lap f) = eig m • S3.project m f := by
  rw [S3.project_eigen (hf.order 2),
    show eig m = ((-(m:ℝ)*(m+2):ℝ):ℂ) by simp [eig], Complex.coe_smul]

lemma project_lap (hf : Cm S3 ∞ f) (m k) :
    project m k (S3.lap f) = eig m • project m k f := by
  rw [project, right_lap hf, left_smul (cont_right hf.continuous _)]; rfl

lemma project_curl (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (m k) :
    project m k (curl f) = κ m k • project m k f := by
  have hg := (cm_lap (cm_mirror hf)).continuous
  apply smul_right_injective _ (by norm_num : (8 : ℂ) ≠ 0)
  beta_reduce
  rw [← project_smul (cm_curl hf).continuous, curl_lap hf hs,
    project_sub (cm_lap hf).continuous (continuous_mirror hg), project_swap hg,
    project_lap hf, project_lap (cm_mirror hf), mirror_smul,
    project_swap hf.continuous, mirror_mirror, smul_smul, ← sub_smul]
  rw [show eig m - eig k = 8 * κ m k by unfold eig κ; ring]

lemma Both.curl_eq (hf : Both m k f) (hs : ∀ p, IsSTF (f p)) :
    curl f = κ m k • f := by
  refine project_ext (cm_curl hf.cm).continuous (continuous_const.smul hf.1.1) ?_
  intro n l
  rw [project_curl hf.cm hs, project_smul hf.1.1, hf.project_eq]
  split
  · rename_i e
    rw [e.1, e.2]
  · rw [smul_zero, smul_zero]

lemma zcm (hf : Cm S3 ∞ f) (z : ℂ) : Cm S3 ∞ (z • f) :=
  (cm_const (y := z)).smul hf

lemma project_shifted (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (m k) :
    project m k (shifted f) = (κ m k - 2) • project m k f := by
  rw [shifted, project_sub (cm_curl hf).continuous (zcm hf _).continuous,
    project_curl hf hs, project_smul hf.continuous, sub_smul]

def defect (m k : ℕ) : ℂ :=
  (κ m k - 2)^2 - (m+1:ℂ)^2

/-- The square expresses this divergence-gradient round trip
(on tensors: divergence first) in terms of Casimirs alone. Its
kernel agrees with that of divergence by `div_ibp`. -/
lemma project_grad_div (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (m k) :
    (3 / 2 : ℂ) • project m k (grad (div f)) = defect m k • project m k f := by
  have e := shifted_sq hf hs
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add] at e
  rw [← project_smul (cm_grad (cm_div hf)).continuous, ← e,
    project_sub (cm_shifted (cm_shifted hf)).continuous
      (hf.continuous.sub (cm_lap hf).continuous),
    project_sub hf.continuous (cm_lap hf).continuous,
    project_shifted (cm_shifted hf) (stf_shifted hf hs),
    project_shifted hf hs, project_lap hf]
  unfold defect eig
  module

lemma defect_zero_iff (ht : 4 ≤ m+k) : defect m k = 0 ↔ Gap m k := by
  have fac : defect m k =
      ((k:ℂ) - (m+4)) * ((m:ℂ) - (k+4)) *
        ((m:ℂ)+k+6) * (((m:ℂ)+k)-2) * (-1/64) := by
    unfold defect κ
    ring
  rw [fac, mul_eq_zero, or_iff_left (by norm_num : (-1/64:ℂ) ≠ 0),
    mul_eq_zero, or_iff_left, mul_eq_zero, or_iff_left, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, Gap]
  · norm_cast
  · exact_mod_cast (by omega : m+k+6 ≠ 0)
  · rw [sub_eq_zero]
    exact_mod_cast (by omega : m+k ≠ 2)

lemma Gap.tri (h : Gap m k) : 4 ≤ m+k := by unfold Gap at h; omega

lemma stf_project (hf : Continuous f) (hs : ∀ p, IsSTF (f p)) (m k) :
    ∀ p, IsSTF (project m k f p) :=
  stf_left (cont_right hf m) (stf_s3_project hf hs m) k

lemma IsTT.gapped (hf : IsTT f) : Gapped f := by
  have hc := hf.smooth.continuous
  refine ⟨hc, fun m k h => ?_⟩
  have e := project_grad_div hf.smooth hf.stf m k
  rw [hf.div_eq, grad_zero, project_zero, smul_zero] at e
  by_contra hn
  have ht := (both_project hc m k).triangle (stf_project hc hf.stf _ _) hn
  exact h ((defect_zero_iff ht).mp ((smul_eq_zero.mp e.symm).resolve_right hn))

lemma Both.gap_stf (hf : Both m k f) (h : Gap m k) (p) : IsSTF (f p) := by
  rcases h with rfl | rfl
  · exact hf.stf (by omega) p
  · rw [← mirror_mirror f]
    exact mirror_stf (hf.swap.stf (by omega)) p

lemma Gapped.stf (hf : Gapped f) (p) : IsSTF (f p) := by
  have hs (m k q) : IsSTF (project m k f q) := by
    by_cases h : Gap m k
    · exact (both_project hf.1 m k).gap_stf h q
    rw [hf.2 m k h]; exact IsSTF.zero
  rw [stf_iff]
  refine congrFun (f := fun q => flaw (f q))
    (S3.project_ext (flaw.continuous.comp hf.1) continuous_zero ?_) p
  intro m
  rw [S3.project_zero, S3.project_clm (S3.ci hf.1)]
  funext q
  rw [Pi.zero_apply, ← stf_iff, ← sum_left (S3.project_deg (S3.ci hf.1) m), Finset.sum_apply]
  exact IsSTF.sum fun k _ => hs m k q

lemma Gapped.tt (hf : Gapped f) (hc : Cm S3 ∞ f) : IsTT f := by
  refine ⟨hc, hf.stf, (grad_div_eq_zero_iff hc hf.stf).mp ?_⟩
  refine project_ext (cm_grad (cm_div hc)).continuous continuous_zero fun m k => ?_
  rw [project_zero]
  apply (smul_eq_zero.mp ?_).resolve_left (by norm_num : (3/2:ℂ) ≠ 0)
  rw [project_grad_div hc hf.stf]
  by_cases h : Gap m k
  · rw [(defect_zero_iff h.tri).mpr h, zero_smul]
  · rw [hf.2 m k h, smul_zero]

lemma Both.gapped (hf : Both m k f) (h : Gap m k) : Gapped f := by
  refine ⟨hf.1.1, fun n l hn => ?_⟩
  rw [hf.project_eq, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact hn h

lemma Both.tt (hf : Both m k f) (h : Gap m k) : IsTT f :=
  (hf.gapped h).tt hf.cm

lemma Both.tt_gap (hf : Both m k f) (ht : IsTT f) (hne : f ≠ 0) : Gap m k := by
  by_contra h
  have e := ht.gapped.2 m k h
  rw [hf.project_eq, ite_eq_left ⟨rfl, rfl⟩] at e
  exact hne e

lemma Gapped.add (hf : Gapped f) (hg : Gapped g) : Gapped (f + g) :=
  ⟨hf.1.add hg.1, fun m k h => by
    rw [project_add hf.1 hg.1, hf.2 m k h, hg.2 m k h, add_zero]⟩

lemma Gapped.smul (hf : Gapped f) (z : ℂ) : Gapped (z • f) :=
  ⟨continuous_const.smul hf.1, fun m k h => by
    rw [project_smul hf.1, hf.2 m k h, smul_zero]⟩

lemma Gap.symm (h : Gap m k) : Gap k m := Or.symm h

lemma Gapped.mirror (hf : Gapped f) : Gapped (mirror f) :=
  ⟨continuous_mirror hf.1, fun _ _ h => by
    rw [project_swap hf.1, hf.2 _ _ (fun h' => h h'.symm), mirror_zero]⟩

lemma bar_zero : bar (0 : SpaceF) = 0 := funext fun _ => map_zero barL

lemma right_bar (hf : Continuous f) (m) :
    S3.project m (bar f) = bar (S3.project m f) :=
  S3.project_clm (S3.ci hf) barL _

lemma project_bar (hf : Continuous f) (m k) :
    project m k (bar f) = bar (project m k f) := by
  rw [project, right_bar hf, leftProject, mirror_bar,
    right_bar (continuous_mirror (cont_right hf _)), mirror_bar]
  rfl

lemma Gapped.bar (hf : Gapped f) : Gapped (bar f) :=
  ⟨cont_bar hf.1, fun _ _ h => by rw [project_bar hf.1, hf.2 _ _ h, bar_zero]⟩

lemma IsTT.add (hf : IsTT f) (hg : IsTT g) : IsTT (f + g) :=
  (hf.gapped.add hg.gapped).tt (hf.smooth.add hg.smooth)

lemma IsTT.smul (hf : IsTT f) (z : ℂ) : IsTT (z • f) :=
  (hf.gapped.smul z).tt (zcm hf.smooth z)

lemma IsTT.mirror (hf : IsTT f) : IsTT (mirror f) :=
  hf.gapped.mirror.tt (cm_mirror hf.smooth)

lemma IsTT.bar (hf : IsTT f) : IsTT (bar f) :=
  hf.gapped.bar.tt (hf.smooth.postcomp barL.contDiff)

/-! ## Cotton -/

lemma lap_add (hf : Cm S3 ∞ f) (hg : Cm S3 ∞ g) :
    S3.lap (f+g) = S3.lap f + S3.lap g := by
  have h : Cm S3 ∞ (f+g) := hf.add hg
  refine project_ext (cm_lap h).continuous
    ((cm_lap hf).continuous.add (cm_lap hg).continuous) fun m k => ?_
  rw [project_lap h, project_add hf.continuous hg.continuous,
    project_add (cm_lap hf).continuous (cm_lap hg).continuous,
    project_lap hf, project_lap hg, smul_add]

def front (f : SpaceF) : SpaceF :=
  curl (curl f) - curl f + (4 : ℂ)⁻¹ • S3.lap f

lemma cm_front (hf : Cm S3 ∞ f) : Cm S3 ∞ (front f) :=
  ((cm_curl (cm_curl hf)).sub (cm_curl hf)).add (zcm (cm_lap hf) (4:ℂ)⁻¹)

lemma cm_cotton (hf : Cm S3 ∞ f) : Cm S3 ∞ (cotton f) :=
  cm_curl (cm_front hf)

lemma cotton_add (hf : Cm S3 ∞ f) (hg : Cm S3 ∞ g) :
    cotton (f+g) = cotton f + cotton g := by
  rw [cotton, curl_add hf hg, curl_add (cm_curl hf) (cm_curl hg),
    lap_add hf hg, smul_add, add_sub_add_comm, add_add_add_comm]
  exact curl_add (cm_front hf) (cm_front hg)

lemma stf_front (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (p) :
    IsSTF (front f p) :=
  ((stf_curl (cm_curl hf) (stf_curl hf hs) p).sub (stf_curl hf hs p)).add
    ((stf_lap hf hs p).smul (4:ℂ)⁻¹)

def coeff (m k : ℕ) : ℂ :=
  κ m k * (κ m k ^ 2 - κ m k + eig m / 4)

lemma project_cotton (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (m k) :
    project m k (cotton f) = coeff m k • project m k f := by
  have h := cm_curl hf
  have hc : Continuous (curl (curl f) - curl f) := (cm_curl h).continuous.sub h.continuous
  change project m k (curl (front f)) = _
  rw [project_curl (cm_front hf) (stf_front hf hs), front,
    project_add hc (zcm (cm_lap hf) _).continuous,
    project_smul (cm_lap hf).continuous, project_lap hf,
    project_sub (cm_curl h).continuous h.continuous, project_curl h (stf_curl hf hs),
    project_curl hf hs]
  unfold coeff
  module

/-- Cotton lands in TT: on all three non-extremal gaps its
multiplier vanishes. At an extremal gap we get instead the
signed cubic multiplier (`coeff_index`). -/
lemma tt_cotton (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) : IsTT (cotton f) := by
  refine Gapped.tt ⟨(cm_cotton hf).continuous, fun m k h => ?_⟩ (cm_cotton hf)
  rw [project_cotton hf hs]
  by_cases hz : project m k f = 0
  · rw [hz, smul_zero]
  have hb := (both_project hf.continuous m k).band hz
  have h0 : coeff m k = 0 := by
    rcases (show k = m ∨ k = m+2 ∨ m = k+2 by unfold Gap at h; omega) with rfl|rfl|rfl
    all_goals unfold coeff κ eig; push_cast; ring
  rw [h0, zero_smul]

lemma Gapped.zero : Gapped 0 :=
  ⟨continuous_zero, fun _ _ _ => project_zero ..⟩

lemma IsTT.zero : IsTT 0 := Gapped.zero.tt cm_const

lemma tt_wave (i : Index) : IsTT (wave i) := (both_wave i).tt (gap_wave i)

/-! ## Signed frequencies and amplitudes -/

lemma amp_project_self (hf : Continuous f) (i) :
    amp i (project (right i) (left i) f) = amp i f := by simp [amp_project hf]

lemma κ_index (i : Index) : κ (right i) (left i) = (note i : ℂ) := by
  obtain ⟨b, k⟩ := i
  cases b <;> simp [κ, right, left, note, sign, pitch, GMode.freq] <;> ring

lemma curl_wave (i : Index) : curl (wave i) = (note i : ℂ) • wave i := by
  rw [(both_wave i).curl_eq (tt_wave i).stf, κ_index]

lemma amp_curl (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (i) :
    amp i (curl f) = note i * amp i f := by
  rw [← amp_project_self (cm_curl hf).continuous, project_curl hf hs, amp_smul,
    amp_project_self hf.continuous, κ_index]

def cubic (i : Index) : ℂ :=
  (3/4 : ℂ) * note i * ((pitch i : ℂ)^2 - 1)

lemma coeff_index (i : Index) : coeff (right i) (left i) = cubic i := by
  rw [coeff, κ_index]
  obtain ⟨b, k⟩ := i
  cases b <;> simp [right, cubic, note, sign, pitch, GMode.freq, eig] <;> ring

lemma three_le_pitch (i : Index) : 3 ≤ (pitch i : ℝ) := by
  simp [pitch, GMode.freq]

lemma norm_note (i : Index) : ‖(note i : ℂ)‖ = pitch i := by
  cases h : i.1 <;> simp [note, sign, h]

lemma norm_cubic (i : Index) : 1 ≤ ‖cubic i‖ := by
  have hp := three_le_pitch i
  rw [cubic, norm_mul, norm_mul, norm_note,
    show ((pitch i:ℂ)^2-1) = ((((pitch i:ℝ)^2-1):ℝ):ℂ) by simp,
    Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  norm_num
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)

lemma cubic_ne (i : Index) : cubic i ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (norm_cubic i))

lemma amp_cotton (hf : Cm S3 ∞ f) (hs : ∀ p, IsSTF (f p)) (i) :
    amp i (cotton f) = cubic i * amp i f := by
  rw [← amp_project_self (cm_cotton hf).continuous, project_cotton hf hs, amp_smul,
    amp_project_self hf.continuous, coeff_index]

lemma cotton_grad (hu : Cm S3 ∞ u) : cotton (grad u) = 0 := by
  refine (tt_cotton (cm_grad hu) (stf_grad _)).gapped.ext Gapped.zero fun i => ?_
  rw [amp_cotton (cm_grad hu) (stf_grad _), amp_zero, amp, (tt_wave i).ip_grad hu,
    zero_div, mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
