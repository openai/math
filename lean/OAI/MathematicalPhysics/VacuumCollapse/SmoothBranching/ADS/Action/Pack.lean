module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack.APIMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Packing fibers into complex coordinates

Real fields are encoded as complex vectors by a choice of real coordinate
system. Matrices in packed bases are the complex extensions of real linear
maps. We also use Fourier coefficients of fields in these coordinates, to
define complexified operators on states in the ADS action (`xlocal`).

Highlights:

* `enc`, `re`, `im`: encode/decode via real coordinate isomorphisms
* `matrix_ext_enc`: determine complex matrices by testing on encoded vectors
* `cf`: combine `enc` with cylinder Fourier analysis
* `toFn_cf_at`, `cf_toFn`: the dictionary between real fields and arrays
* `cop_ext`: determine operator matrices by testing on smooth real fields
* `wnorm_cf_le`, `lpNorm_le_wnorm_cf`: L² norm equivalence

Matrix norms are entrywise sup (cf. `Base.API`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix ComplexConjugate
open RM

/-! ## Finite coordinates -/

section

variable {E F G I J K : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
variable (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) (e' : G ≃ₗ[ℝ] (K → ℝ))
variable {f : E → F}

def enc : E →ₗ[ℝ] (I → ℂ) :=
  LinearMap.pi fun i => Complex.ofRealAm.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ d.toLinearMap

def re : (I → ℂ) →ₗ[ℝ] E :=
  d.symm.toLinearMap ∘ₗ LinearMap.pi fun i => Complex.reCLM.toLinearMap ∘ₗ LinearMap.proj i

def im : (I → ℂ) →ₗ[ℝ] E :=
  d.symm.toLinearMap ∘ₗ LinearMap.pi fun i => Complex.imCLM.toLinearMap ∘ₗ LinearMap.proj i

theorem enc_apply (x : E) (i : I) : enc d x i = ↑(d x i) := rfl

theorem apply_re (z : I → ℂ) (i : I) : d (re d z) i = (z i).re :=
  congrFun (d.apply_symm_apply _) i

theorem apply_im (z : I → ℂ) (i : I) : d (im d z) i = (z i).im :=
  congrFun (d.apply_symm_apply _) i

attribute [irreducible] enc re im

theorem conj_enc (x : E) (i : I) : conj (enc d x i) = enc d x i := by
  rw [enc_apply, Complex.conj_ofReal]

theorem star_enc (x : E) : star (enc d x) = enc d x := funext (conj_enc d x)

theorem re_enc (x : E) : re d (enc d x) = x :=
  d.injective (funext fun i => by rw [apply_re, enc_apply, Complex.ofReal_re])

theorem im_enc (x : E) : im d (enc d x) = 0 :=
  d.injective (funext fun i => by rw [apply_im, enc_apply, Complex.ofReal_im, map_zero]; rfl)

theorem re_add_im (z : I → ℂ) :
    enc d (re d z) + Complex.I • enc d (im d z) = z := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, enc_apply, enc_apply, apply_re, apply_im,
    mul_comm, Complex.re_add_im]

theorem re_I (z : I → ℂ) : re d (Complex.I • z) = -im d z := by
  apply d.injective
  funext i
  simp only [apply_re, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, map_neg, Pi.neg_apply, apply_im]

theorem im_I (z : I → ℂ) : im d (Complex.I • z) = re d z := by
  apply d.injective
  funext i
  simp only [apply_im, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, apply_re]

theorem enc_injective : Function.Injective (enc d) := Function.LeftInverse.injective (re_enc d)

theorem enc_re_of_star {z : I → ℂ} (hz : star z = z) : enc d (re d z) = z := by
  funext i
  rw [enc_apply, apply_re]
  exact Complex.conj_eq_iff_re.mp (congrFun hz i)

theorem vector_eq [DecidableEq I] (i : I) : vector d i = d.symm (Pi.single i 1) := by
  unfold vector
  congr! 3

theorem apply_vector [DecidableEq I] (i j : I) : d (vector d i) j = if j = i then 1 else 0 := by
  rw [vector_eq, LinearEquiv.apply_symm_apply, Pi.single_apply]

theorem enc_vector [DecidableEq I] (i : I) : enc d (vector d i) = Pi.single i 1 := by
  funext j
  simp only [enc_apply, apply_vector, Pi.single_apply]
  split <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]

theorem matrix_apply (f : E → F) (j : J) (i : I) :
    matrix d e f j i = ↑(e (f (vector d i)) j) := rfl

theorem matrix_apply_enc (f : E → F) (j : J) (i : I) :
    matrix d e f j i = enc e (f (vector d i)) j := by
  rw [matrix_apply, enc_apply]

theorem conj_matrix (f : E → F) (j : J) (i : I) :
    conj (matrix d e f j i) = matrix d e f j i := Complex.conj_ofReal _

theorem matrix_adjoint (f : E → F) :
    (matrix d e f)ᴴ = (matrix d e f)ᵀ :=
  Matrix.ext fun i j => conj_matrix d e f j i

theorem matrix_id [DecidableEq I] : matrix d d id = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.one_apply, matrix_apply, id_eq, apply_vector]
  split <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]

section
variable [Fintype I]

theorem sum_vector (x : E) : ∑ i, d x i • vector d i = x := by
  classical
  apply d.injective
  funext j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, apply_vector,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem dot_enc (x y : E) : enc d x ⬝ᵥ enc d y = ↑(d x ⬝ᵥ d y) := by
  simp only [dotProduct, enc_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem matrix_ext_enc {A B : Matrix J I ℂ}
    (h : ∀ x, A *ᵥ enc d x = B *ᵥ enc d x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => by rw [← enc_vector d]; exact h _

theorem matrix_mulVec_enc (hf : IsLinearMap ℝ f) (x : E) :
    matrix d e f *ᵥ enc d x = enc e (f x) := by
  let L := enc e ∘ₗ IsLinearMap.mk' f hf
  change _ = L x
  conv_rhs => rw [← sum_vector d x, map_sum]
  funext j
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change matrix d e f j i * enc d x i = _
  rw [matrix_apply_enc, enc_apply d, map_smul, Pi.smul_apply, Complex.real_smul, mul_comm]
  rfl

theorem matrix_mulVec (hf : IsLinearMap ℝ f) (z : I → ℂ) :
    matrix d e f *ᵥ z = enc e (f (re d z)) + Complex.I • enc e (f (im d z)) := by
  conv_lhs => rw [← re_add_im d z]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, matrix_mulVec_enc d e hf, matrix_mulVec_enc d e hf]

theorem re_matrix_mulVec (hf : IsLinearMap ℝ f) (z : I → ℂ) :
    re e (matrix d e f *ᵥ z) = f (re d z) := by
  rw [matrix_mulVec d e hf, map_add, re_enc, re_I, im_enc, neg_zero, add_zero]

theorem im_matrix_mulVec (hf : IsLinearMap ℝ f) (z : I → ℂ) :
    im e (matrix d e f *ᵥ z) = f (im d z) := by
  rw [matrix_mulVec d e hf, map_add, im_enc, im_I, re_enc, zero_add]

theorem matrix_comp (hf : IsLinearMap ℝ f) (h : G → E) :
    matrix e' e (f ∘ h) = matrix d e f * matrix e' d h := by
  refine Matrix.ext fun j k => ?_
  have H := congrFun (matrix_mulVec_enc d e hf (h (vector e' k))) j
  rw [matrix_apply_enc, Function.comp_apply, ← H]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (matrix d e f j i * ·) (matrix_apply_enc e' d h i k).symm

/-- Extensionality by testing the packed basis using dot products. -/
theorem ext_dot_enc {z w : I → ℂ}
    (h : ∀ x, z ⬝ᵥ enc d x = w ⬝ᵥ enc d x) : z = w := by
  classical
  funext i
  simpa only [enc_vector, dotProduct_single, mul_one] using h (vector d i)

variable [Fintype J]

theorem matrix_ext_dot_enc {A B : Matrix J I ℂ}
    (h : ∀ x y, (A *ᵥ enc d x) ⬝ᵥ enc e y = (B *ᵥ enc d x) ⬝ᵥ enc e y) : A = B :=
  matrix_ext_enc d fun x => ext_dot_enc e (h x)

theorem matrix_transpose_mulVec_dot_enc (hf : IsLinearMap ℝ f) (z : J → ℂ) (x : E) :
    ((matrix d e f)ᵀ *ᵥ z) ⬝ᵥ enc d x = z ⬝ᵥ enc e (f x) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, matrix_mulVec_enc d e hf]

theorem matrix_transpose (hf : IsLinearMap ℝ f) {g : F → E} (hg : IsLinearMap ℝ g)
    (h : ∀ x y, e (f x) ⬝ᵥ e y = d x ⬝ᵥ d (g y)) :
    (matrix d e f)ᵀ = matrix e d g := by
  refine matrix_ext_dot_enc e d fun y x => ?_
  rw [matrix_transpose_mulVec_dot_enc d e hf, matrix_mulVec_enc e d hg, dot_enc, dot_enc,
    dotProduct_comm _ (e (f x)), h, dotProduct_comm]

end

/-- Fourier coefficients of a real field, packed into complex coordinates. -/
def cf [Period] : (ESU → E) →ₗ[ℝ] CField I :=
  coeff.restrictScalars ℝ ∘ₗ LinearMap.pi fun p => enc d ∘ₗ LinearMap.proj p

theorem cf_def [Period] (u : ESU → E) : cf d u = coeff (fun p => enc d (u p)) := rfl

attribute [irreducible] cf

theorem cf_re_add_im [Period] (U : ESU → I → ℂ) :
    cf d (fun p => re d (U p)) + Complex.I • cf d (fun p => im d (U p)) = coeff U := by
  rw [cf_def, cf_def, ← map_smul, ← map_add]
  exact congrArg coeff (funext fun p => re_add_im d (U p))

end

/-! ## Fourier bridge -/

open Micro MeasureTheory
open scoped ContDiff FastInstances

variable {E F I J : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))

variable {u v : ESU → E}

theorem bar_cf [BaseAPI] [Period] (u : ESU → E) :
    barOp (cf d u) = cf d u := by
  rw [cf_def, barOp_coeff]
  exact congrArg coeff (funext fun p => star_enc d (u p))

theorem cf_congr [BaseAPI] [Period] (h : u =ᵐ[cylVol] v) :
    cf d u = cf d v := by
  rw [cf_def, cf_def]
  exact coeff_congr (h.fun_comp (enc d))

variable [Fintype I]

/-- A linear map as a CLM (without the full equivalence `LinearMap.toContinuousLinearMap`). -/
def asCLM [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) : E →L[ℝ] F :=
  ⟨L, L.continuous_of_finiteDimensional⟩

theorem contDiff_enc {k} : ContDiff ℝ k (enc d) := by
  have := d.symm.finiteDimensional
  exact (asCLM (enc d)).contDiff

theorem contDiff_re {k} : ContDiff ℝ k (re d) := (asCLM (re d)).contDiff

theorem contDiff_im {k} : ContDiff ℝ k (im d) := (asCLM (im d)).contDiff

theorem continuous_enc : Continuous (enc d) := (contDiff_enc d (k := 0)).continuous

theorem memLp_enc {μ : Measure ESU} {p} (hu : MemLp u p μ) :
    MemLp (fun x => enc d (u x)) p μ := by
  have := d.symm.finiteDimensional
  exact (asCLM (enc d)).comp_memLp' hu

section
open scoped Extensions.Matrix
variable [Period]

theorem crep_cf (h : Per u) (hu : MemLp u 2 cylVol) :
    CRep (cf d u) (fun p => enc d (u p)) :=
  ⟨h.map _, memLp_enc d hu, (cf_def d u).symm⟩

variable [BaseAPI]

theorem fits_cf (hu : MemLp u 2 cylVol) : Fits 1 (cf d u) := by
  rw [cf_def]
  exact fits_coeff (memLp_enc d hu)

theorem fits_full_cf (h : Per u) (hu : Cm ESU ∞ u) (s : ℝ) :
    Fits (full s) (cf d u) := by
  rw [cf_def]
  exact fits_full_coeff_infty (h.map _) (hu.postcomp (contDiff_enc d)) s

theorem toFn_cf_at (h : Per u) (hu : MemLp u 2 cylVol) {p} (hc : ContinuousAt u p) :
    toFn (cf d u) p = enc d (u p) :=
  (crep_cf d h hu).toFn_at ((continuous_enc d).continuousAt.comp hc)

theorem toFn_cf (h : Per u) (hc : Continuous u) (p) :
    toFn (cf d u) p = enc d (u p) :=
  toFn_cf_at d h (memLp_cylVol hc) hc.continuousAt

theorem cf_toFn {a : CField I} (ha : Fits 1 a) (hb : barOp a = a) :
    cf d (fun p => re d (toFn a p)) = a := by
  have h : (fun p => enc d (re d (toFn a p))) = toFn a := by
    funext p
    apply enc_re_of_star
    rw [← toFn_barOp ha, hb]
  rw [cf_def, h, coeff_toFn ha]

theorem pair_cf (hu : MemLp u 2 cylVol) (hv : MemLp v 2 cylVol) :
    pair (cf d u) (cf d v) = ↑(∫ p, d (u p) ⬝ᵥ d (v p) ∂cylVol) := by
  rw [cf_def, cf_def, pair_coeff (memLp_enc d hu) (memLp_enc d hv)]
  simp only [star_enc, dot_enc, integral_complex_ofReal]

theorem unit_via_cf (i : CIdx × I) :
    ∃ f g : ESU → E, Per f ∧ Cm ESU ∞ f ∧ Per g ∧ Cm ESU ∞ g ∧
      cf d f + Complex.I • cf d g = unit i :=
  ⟨_, _, (CRep.wave i).per.map (re d), (cm_cWave i).postcomp (contDiff_re d),
    (CRep.wave i).per.map (im d), (cm_cWave i).postcomp (contDiff_im d),
    (cf_re_add_im d (cWave i)).trans (coeff_cWave i)⟩

theorem ext_via_cf {a b : CField I}
    (h : ∀ f, Per f → Cm ESU ∞ f → pair (cf d f) a = pair (cf d f) b) : a = b := by
  funext i
  obtain ⟨f, g, pf, cf', pg, cg, he⟩ := unit_via_cf d i
  rw [← pair_unit_left a i, ← pair_unit_left b i, ← he, pair_add_left, pair_add_left,
    pair_smul_left, pair_smul_left, h f pf cf', h g pg cg]

/-- Matrices of spacetime operators are determined by testing smooth real fields. -/
theorem cop_ext {S T : COp I J}
    (h : ∀ f, Per f → Cm ESU ∞ f → S (cf d f) = T (cf d f)) : S = T := by
  refine MatOp.ext fun j i => ?_
  obtain ⟨f, g, pf, cf', pg, cg, he⟩ := unit_via_cf d i
  change S.col i j = T.col i j
  rw [← MatOp.ap_unit, ← MatOp.ap_unit, ← he, MatOp.ap_add, MatOp.ap_add,
    MatOp.ap_smul, MatOp.ap_smul, h f pf cf', h g pg cg]

variable [Fintype J]
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

theorem cop_ext_pair {S T : COp I J}
    (h : ∀ f, Per f → Cm ESU ∞ f → ∀ g, Per g → Cm ESU ∞ g →
      pair (cf e g) (S (cf d f)) = pair (cf e g) (T (cf d f))) : S = T :=
  cop_ext d fun f pf hf => ext_via_cf e (h f pf hf)

theorem matrixOp_cf {f : ESU → E → F} (hf : ∀ p, IsLinearMap ℝ (f p))
    (hm : MemLp (fun p => matrix d e (f p)) 2 cylVol)
    (hu : MemLp u 2 cylVol) :
    matrixOp (fun p => matrix d e (f p)) (cf d u) = cf e (fun p => f p (u p)) := by
  rw [cf_def, cf_def, matrixOp_coeff hm (memLp_enc d hu)]
  exact congrArg coeff (funext fun p => matrix_mulVec_enc d e (hf p) (u p))

theorem constOp_cf {f : E → F} (hf : IsLinearMap ℝ f)
    (hu : MemLp u 2 cylVol) :
    matrixOp (fun _ => matrix d e f) (cf d u) = cf e (fun p => f (u p)) :=
  matrixOp_cf d e (fun _ => hf) (memLp_const _) hu

end

/-! ## Norm equivalence -/

def packCost : ℝ :=
  max (Real.sqrt (Fintype.card I) * ‖(⟨enc d, continuous_enc d⟩ : E →L[ℝ] (I → ℂ))‖)
    ‖asCLM (re d)‖

theorem packCost_nonneg : 0 ≤ packCost d :=
  (norm_nonneg _).trans (le_max_right _ _)

private theorem lp_clm {p : ENNReal} {μ : Measure ESU} (h : MemLp u p μ)
    (L : E →L[ℝ] F) :
    lpNorm (fun x => L (u x)) p μ ≤ ‖L‖ * lpNorm u p μ := by
  have := lpNorm_mono_real (h.norm.const_smul ‖L‖)
    (f := fun x => L (u x)) (fun x => L.le_opNorm (u x))
  rwa [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg _), lpNorm_norm h.aestronglyMeasurable] at this

variable [Period] [BaseAPI]

theorem wnorm_cf_le (hu : MemLp u 2 cylVol) :
    wnorm 1 (cf d u) ≤ packCost d * lpNorm u 2 cylVol := by
  rw [cf_def]
  let L : E →L[ℝ] (I → ℂ) := ⟨enc d, continuous_enc d⟩
  apply (wnorm_coeff_le (memLp_enc d hu)).trans
  apply (mul_le_mul_of_nonneg_left (lp_clm hu L) (Real.sqrt_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg

theorem lpNorm_le_wnorm_cf (hu : MemLp u 2 cylVol) :
    lpNorm u 2 cylVol ≤ packCost d * wnorm 1 (cf d u) := by
  rw [cf_def]
  let L := asCLM (re d)
  conv_lhs => rw [← show (fun x => L (enc d (u x))) = u from funext fun _ => re_enc d _]
  have hf := memLp_enc d hu
  apply (lp_clm hf L).trans
  exact mul_le_mul (le_max_right _ _) (lpNorm_le_wnorm_coeff hf) lpNorm_nonneg (packCost_nonneg d)

attribute [irreducible] packCost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
