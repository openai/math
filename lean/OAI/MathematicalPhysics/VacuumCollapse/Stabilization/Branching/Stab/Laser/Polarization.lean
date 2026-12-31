module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Complex amplitudes in chart variables

Lorenz condition, TT pairing, circularity. Conventions here for Laser calculations:

* `ζ` is a characteristic covector; `u` is in chart variables. The amplitude is in
  complexified *chart increment* variables.
* `pairTT` is bilinear (not sesquilinear). On Lorenz amplitudes it gives the full
  index contraction of the screen trace-free polarizations, i.e. twice the contraction
  counting the two independent entries. Thus the factor 2 relative to `tt`.
* `intensity` includes conjugation and real part; two-argument version.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Matrix Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

section Complexification
open SmoothBranching.Extensions

variable {ι κ α : Type*} [Fintype κ] [Fintype α]

def cmul (M : Matrix ι κ ℝ) : (κ → ℂ) →L[ℂ] (ι → ℂ) :=
  (M.map Complex.ofReal).mulVecLin.toContinuousLinearMap

lemma cmul_apply (M : Matrix ι κ ℝ) (v : κ → ℂ) :
    cmul M v = M.map Complex.ofReal *ᵥ v := rfl

lemma cmul_coord (M : Matrix ι κ ℝ) (v : κ → ℂ) (i : ι) :
    cmul M v i = ∑ j, M i j • v j := by
  simp [cmul_apply, mulVec, dotProduct]

def cVec : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  .pi fun i ↦ Complex.ofRealCLM.comp (.proj i)

def reVec : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i ↦ Complex.reCLM.comp (.proj i)

def imVec : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i ↦ Complex.imCLM.comp (.proj i)

@[simp] lemma cVec_apply (v : ι → ℝ) (i) : cVec v i = v i := rfl

@[simp] lemma reVec_apply (v : ι → ℂ) (i) : reVec v i = (v i).re := rfl

@[simp] lemma imVec_apply (v : ι → ℂ) (i) : imVec v i = (v i).im := rfl

lemma vec_ext {v w : ι → ℂ} (h : reVec v = reVec w) (g : imVec v = imVec w) : v = w :=
  funext fun i ↦ Complex.ext (congrFun h i) (congrFun g i)

@[simp] lemma reVec_cVec (v : ι → ℝ) : reVec (cVec v) = v := rfl
@[simp] lemma imVec_cVec (v : ι → ℝ) : imVec (cVec v) = 0 := rfl

lemma vec_parts (v : ι → ℂ) :
    cVec (reVec v) + Complex.I • cVec (imVec v) = v := by
  funext i
  simp [mul_comm Complex.I]

lemma reVec_star (v : ι → ℂ) : reVec (star v) = reVec v := rfl

lemma imVec_star (v : ι → ℂ) : imVec (star v) = -imVec v := rfl

lemma star_cVec (v : ι → ℝ) : star (cVec v) = cVec v := by
  funext
  simp

lemma reVec_smul (z : ℂ) (v : ι → ℂ) :
    reVec (z • v) = z.re • reVec v - z.im • imVec v := by funext; simp

lemma imVec_smul (z : ℂ) (v : ι → ℂ) :
    imVec (z • v) = z.re • imVec v + z.im • reVec v := by funext; simp

lemma re_dot (v w : κ → ℂ) :
    (v ⬝ᵥ w).re = reVec v ⬝ᵥ reVec w - imVec v ⬝ᵥ imVec w := by
  simp [dotProduct, Finset.sum_sub_distrib]

lemma im_dot (v w : κ → ℂ) :
    (v ⬝ᵥ w).im = reVec v ⬝ᵥ imVec w + imVec v ⬝ᵥ reVec w := by
  simp [dotProduct, Finset.sum_add_distrib]

lemma dot_star_star (v w : κ → ℂ) :
    star v ⬝ᵥ star w = star (v ⬝ᵥ w) := by
  simp [dotProduct]

lemma map_cmul (M : Matrix ι κ ℝ) (v : κ → ℂ) (L : ℂ →L[ℝ] ℝ) :
    L ∘ (cmul M v) = M *ᵥ (L ∘ v) := by
  funext
  simp only [Function.comp_apply, cmul_coord, mulVec, dotProduct, map_sum, map_smul, smul_eq_mul]

lemma reVec_cmul (M : Matrix ι κ ℝ) (v : κ → ℂ) :
    reVec (cmul M v) = M *ᵥ reVec v := map_cmul M v Complex.reCLM

lemma imVec_cmul (M : Matrix ι κ ℝ) (v : κ → ℂ) :
    imVec (cmul M v) = M *ᵥ imVec v := map_cmul M v Complex.imCLM

lemma cmul_cVec (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    cmul M (cVec v) = cVec (M *ᵥ v) := by
  apply vec_ext <;> simp [reVec_cmul, imVec_cmul]

lemma cmul_mul (M : Matrix ι κ ℝ) (N : Matrix κ α ℝ) (v : α → ℂ) :
    cmul (M * N) v = cmul M (cmul N v) := by
  apply vec_ext <;> simp only [reVec_cmul, imVec_cmul, mulVec_mulVec]

lemma cmul_one [DecidableEq κ] (v : κ → ℂ) :
    cmul (1 : Matrix κ κ ℝ) v = v := by
  apply vec_ext <;> simp only [reVec_cmul, imVec_cmul, one_mulVec]

lemma cmul_star (M : Matrix ι κ ℝ) (v : κ → ℂ) :
    cmul M (star v) = star (cmul M v) := by
  apply vec_ext <;> simp only [reVec_star, imVec_star, reVec_cmul, imVec_cmul, mulVec_neg]

lemma cmul_add (M N : Matrix ι κ ℝ) :
    cmul (M + N) = cmul M + cmul N := by
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.add_apply]
  apply vec_ext <;> simp only [map_add, reVec_cmul, imVec_cmul, add_mulVec]

lemma cmul_smul (r : ℝ) (M : Matrix ι κ ℝ) :
    cmul (r • M) = r • cmul M := by
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.smul_apply]
  apply vec_ext <;> simp only [map_smul, reVec_cmul, imVec_cmul, smul_mulVec]

lemma cmul_zero : cmul (0 : Matrix ι κ ℝ) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.zero_apply]
  apply vec_ext <;> simp only [reVec_cmul, imVec_cmul, map_zero, zero_mulVec]

lemma cmul_sub (M N : Matrix ι κ ℝ) :
    cmul (M - N) = cmul M - cmul N := by
  rw [eq_sub_iff_add_eq, ← cmul_add, sub_add_cancel]

lemma cmul_dot [Fintype ι] (M : Matrix ι κ ℝ) (v : κ → ℂ) (w : ι → ℂ) :
    cmul M v ⬝ᵥ w = v ⬝ᵥ cmul Mᵀ w := by
  rw [cmul_apply, cmul_apply, dotProduct_mulVec]
  rw [show Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ from rfl, vecMul_transpose]

def cmulL [Fintype ι] : Matrix ι κ ℝ →L[ℝ] ((κ → ℂ) →L[ℂ] (ι → ℂ)) :=
  LinearMap.toContinuousLinearMap ⟨⟨cmul, cmul_add⟩, cmul_smul⟩

lemma cmulL_apply [Fintype ι] (M : Matrix ι κ ℝ) : cmulL M = cmul M := rfl

lemma cmul_cd [Fintype ι] {M : E → Matrix ι κ ℝ} {v : E → κ → ℂ}
    (hM : ContDiffAt ℝ n M x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ cmul (M y) (v y)) x := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  simp only [cmul_coord]
  exact ContDiffAt.sum fun j _ ↦ (hM.matrix_elem i j).smul (contDiffAt_pi.mp hv j)

end Complexification

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ

def lorOK (u : G) (ζ : X) (A : Z) : Prop :=
  cmul (sC u ζ) A = 0

def pairTT (u : G) (A B : Z) : ℂ :=
  2 * (A ⬝ᵥ cmul (tt u) B)

def intensity (u : G) (A B : Z) : ℝ :=
  (pairTT u A (star B)).re

def circular (u : G) (ζ : X) (A : Z) : Prop :=
  lorOK u ζ A ∧ pairTT u A A = 0

section Lorenz

variable {u : G} {ζ : X} {A B : Z}

lemma lorOK.zero : lorOK u ζ 0 := map_zero _

lemma lorOK.add (h : lorOK u ζ A) (g : lorOK u ζ B) : lorOK u ζ (A+B) := by
  rw [lorOK, map_add, h, g, add_zero]

lemma lorOK.sub (h : lorOK u ζ A) (g : lorOK u ζ B) : lorOK u ζ (A-B) := by
  rw [lorOK, map_sub, h, g, sub_zero]

lemma lorOK.neg (h : lorOK u ζ A) : lorOK u ζ (-A) := by
  rw [lorOK, map_neg, h, neg_zero]

lemma lorOK.smul (h : lorOK u ζ A) (z : ℂ) : lorOK u ζ (z • A) := by
  rw [lorOK, map_smul, h, smul_zero]

lemma lorOK.real_smul (h : lorOK u ζ A) (z : ℝ) : lorOK u ζ (z • A) := by
  simpa only [Complex.coe_smul] using h.smul (z:ℂ)

lemma lorOK.star (h : lorOK u ζ A) : lorOK u ζ (star A) := by
  rw [lorOK, cmul_star, h, star_zero]

lemma lorOK.scale (h : lorOK u ζ A) (c : ℝ) : lorOK u (c • ζ) A := by
  rw [lorOK, sC_smul, cmul_smul, _root_.smul_apply, h, smul_zero]

lemma lorOK_smul_iff {z : ℂ} (hz : z ≠ 0) : lorOK u ζ (z • A) ↔ lorOK u ζ A := by
  rw [lorOK, lorOK, map_smul, smul_eq_zero, or_iff_right hz]

lemma lorOK_parts_iff : lorOK u ζ A ↔
    sC u ζ *ᵥ reVec A = 0 ∧ sC u ζ *ᵥ imVec A = 0 := by
  rw [← reVec_cmul, ← imVec_cmul, lorOK]
  constructor
  · intro h; rw [h, map_zero, map_zero]; trivial
  · rintro ⟨h, g⟩; exact vec_ext (by rw [h, map_zero]) (by rw [g, map_zero])

lemma lorOK_lift_iff : lorOK u ζ A ↔
    cmul (lorenz (body u) ζ) (cmul (lift u) A) = 0 := by
  rw [lorOK, sC, cmul_mul]

lemma lorOK_proj_iff (hu : Good u) (hζ : ζ ≠ 0) :
    lorOK u ζ A ↔ cmul (proj2 u ζ) A = 0 := by
  constructor
  · intro h
    rw [proj2, cmul_mul, h, map_zero]
  · intro h
    rw [lorOK, ← sC_proj2 hu hζ, cmul_mul, h, map_zero]

lemma lorOK_project (hu : Good u) (hζ : ζ ≠ 0) (A : Z) :
    lorOK u ζ (A - cmul (proj2 u ζ) A) := by
  rw [lorOK, map_sub, ← cmul_mul, sC_proj2 hu hζ, sub_self]

lemma lorOK_gauge (hu : Good u) (hp : quadChar (body u) ζ = 0) (v : Ix → ℂ) :
    lorOK u ζ (cmul (sJ u ζ) v) := by
  rw [lorOK, ← cmul_mul, sC_sJ_zero hu hp, cmul_zero, _root_.zero_apply]

end Lorenz

section TT

variable (u : G)

lemma pairTT_zero_left (B : Z) : pairTT u 0 B = 0 := by simp [pairTT]

lemma pairTT_zero_right (A : Z) : pairTT u A 0 = 0 := by simp [pairTT]

lemma pairTT_add_left (A A' B : Z) :
    pairTT u (A + A') B = pairTT u A B + pairTT u A' B := by
  simp only [pairTT, add_dotProduct, mul_add]

lemma pairTT_add_right (A B B' : Z) :
    pairTT u A (B + B') = pairTT u A B + pairTT u A B' := by
  simp only [pairTT, map_add, dotProduct_add, mul_add]

lemma pairTT_smul_left (z : ℂ) (A B : Z) :
    pairTT u (z • A) B = z * pairTT u A B := by
  rw [pairTT, pairTT, smul_dotProduct, smul_eq_mul, mul_left_comm]

lemma pairTT_smul_right (z : ℂ) (A B : Z) :
    pairTT u A (z • B) = z * pairTT u A B := by
  rw [pairTT, pairTT, map_smul, dotProduct_smul, smul_eq_mul, mul_left_comm]

lemma pairTT_real_smul_left (r : ℝ) (A B : Z) :
    pairTT u (r • A) B = r • pairTT u A B := by
  rw [← Complex.coe_smul, pairTT_smul_left, Complex.real_smul]

lemma pairTT_real_smul_right (r : ℝ) (A B : Z) :
    pairTT u A (r • B) = r • pairTT u A B := by
  rw [← Complex.coe_smul, pairTT_smul_right, Complex.real_smul]

lemma pairTT_neg_left (A B : Z) : pairTT u (-A) B = -pairTT u A B := by simp [pairTT]

lemma pairTT_neg_right (A B : Z) : pairTT u A (-B) = -pairTT u A B := by simp [pairTT]

lemma pairTT_star (A B : Z) : pairTT u (star A) (star B) = star (pairTT u A B) := by
  rw [pairTT, pairTT, cmul_star, dot_star_star]
  simp

lemma pairTT_sym {u : G} (hu : Good u) (A B : Z) :
    pairTT u A B = pairTT u B A := by
  rw [pairTT, pairTT, dotProduct_comm, cmul_dot, (tt_sym hu).eq]

lemma pairTT_re (A B : Z) :
    (pairTT u A B).re =
      2 * (reVec A ⬝ᵥ (tt u *ᵥ reVec B) - imVec A ⬝ᵥ (tt u *ᵥ imVec B)) := by
  simp [pairTT, re_dot, reVec_cmul, imVec_cmul]

lemma pairTT_im (A B : Z) :
    (pairTT u A B).im =
      2 * (reVec A ⬝ᵥ (tt u *ᵥ imVec B) + imVec A ⬝ᵥ (tt u *ᵥ reVec B)) := by
  simp [pairTT, im_dot, reVec_cmul, imVec_cmul]

lemma pairTT_real (a b : G) :
    pairTT u (cVec a) (cVec b) = ((2 * (a ⬝ᵥ (tt u *ᵥ b)) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [pairTT_re]; simp
  · rw [pairTT_im]; simp

lemma pairTT_gauge {u : G} (hu : Good u) {A : Z} {ζ : X}
    (h : lorOK u ζ A) (v : Ix → ℂ) :
    pairTT u (cmul (sJ u ζ) v) A = 0 := by
  rw [pairTT, cmul_dot, ← cmul_mul, sJ_tt hu, h, dotProduct_zero, mul_zero]

lemma pairTT_lift (A B : Z) :
    pairTT u A B =
      2 * ((dvol (body u))⁻¹ •
        (cmul (lift u) A ⬝ᵥ cmul (dewitt (body u)) (cmul (lift u) B))) := by
  rw [pairTT, tt, cmul_smul, _root_.smul_apply, dotProduct_smul, cmul_mul, cmul_mul, cmul_dot]

lemma intensity_eq (A B : Z) :
    intensity u A B =
      2 * (reVec A ⬝ᵥ (tt u *ᵥ reVec B) + imVec A ⬝ᵥ (tt u *ᵥ imVec B)) := by
  rw [intensity, pairTT_re, reVec_star, imVec_star, mulVec_neg, dotProduct_neg, sub_neg_eq_add]

lemma intensity_zero_left (B : Z) : intensity u 0 B = 0 := by simp [intensity, pairTT_zero_left]

lemma intensity_zero_right (A : Z) : intensity u A 0 = 0 := by simp [intensity, pairTT_zero_right]

lemma intensity_add_left (A A' B : Z) :
    intensity u (A + A') B = intensity u A B + intensity u A' B := by
  simp only [intensity, pairTT_add_left, Complex.add_re]

lemma intensity_add_right (A B B' : Z) :
    intensity u A (B + B') = intensity u A B + intensity u A B' := by
  simp only [intensity, star_add, pairTT_add_right, Complex.add_re]

lemma intensity_smul_left (r : ℝ) (A B : Z) :
    intensity u (r • A) B = r * intensity u A B := by
  simp [intensity, pairTT_real_smul_left]

lemma intensity_smul_right (r : ℝ) (A B : Z) :
    intensity u A (r • B) = r * intensity u A B := by
  simp [intensity, pairTT_real_smul_right]

lemma intensity_scale (z : ℂ) (A B : Z) :
    intensity u (z • A) (z • B) = ‖z‖^2 * intensity u A B := by
  rw [intensity, intensity, star_smul, pairTT_smul_left, pairTT_smul_right, ← mul_assoc,
      Complex.star_def, Complex.mul_conj]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.normSq_eq_norm_sq]

lemma intensity_sym {u : G} (hu : Good u) (A B : Z) :
    intensity u A B = intensity u B A := by
  rw [intensity, intensity, pairTT_sym hu, ← star_star A, pairTT_star]
  simp

lemma pairTT_star_self {u : G} (hu : Good u) (A : Z) :
    pairTT u A (star A) = intensity u A A := by
  have h : star (pairTT u A (star A)) = pairTT u A (star A) := by
    rw [← pairTT_star, star_star, pairTT_sym hu]
  exact (Complex.conj_eq_iff_re.mp h).symm

lemma intensity_I_self {u : G} (hu : Good u) (A : Z) :
    intensity u (Complex.I • A) A = 0 := by
  rw [intensity, pairTT_smul_left, pairTT_star_self hu]; simp

lemma pairTT_cd {u : E → G} {A B : E → Z}
    (hu : ContDiffAt ℝ n u x) (h : Good (u x))
    (ha : ContDiffAt ℝ n A x) (hb : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun y ↦ pairTT (u y) (A y) (B y)) x := by
  have hc := cmul_cd (tt_cd hu h) hb
  exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦
    (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hc i))

lemma intensity_cd {u : E → G} {A B : E → Z}
    (hu : ContDiffAt ℝ n u x) (h : Good (u x))
    (ha : ContDiffAt ℝ n A x) (hb : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun y ↦ intensity (u y) (A y) (B y)) x := by
  have hb' : ContDiffAt ℝ n (fun y ↦ star (B y)) x :=
    contDiffAt_pi.mpr fun i ↦ Complex.conjCLE.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hb i)
  exact Complex.reCLM.contDiff.contDiffAt.comp x (pairTT_cd hu h ha hb')

end TT

section Circular

variable {u : G} {ζ : X} {A : Z}

lemma circular.zero : circular u ζ 0 := ⟨.zero, pairTT_zero_left _ _⟩

lemma circular.smul (h : circular u ζ A) (z : ℂ) : circular u ζ (z • A) :=
  ⟨h.1.smul z, by rw [pairTT_smul_left, pairTT_smul_right, h.2, mul_zero, mul_zero]⟩

lemma circular.real_smul (h : circular u ζ A) (z : ℝ) : circular u ζ (z • A) := by
  simpa only [Complex.coe_smul] using h.smul (z:ℂ)

lemma circular.star (h : circular u ζ A) : circular u ζ (star A) :=
  ⟨h.1.star, by rw [pairTT_star, h.2, star_zero]⟩

lemma circular.scale (h : circular u ζ A) (r : ℝ) : circular u (r • ζ) A :=
  ⟨h.1.scale r, h.2⟩

end Circular

section Screens
open scoped SmoothBranching.SmoothAt

local notation "Pair" => (Fin 2 → X)

/-- Two complex polarization entries relative to a screen. -/
def screenAmp (u : G) (e : Pair) (A : Z) : Fin 2 → ℂ :=
  cmul (screen e) (cmul (lift u) A)

/-- Lift two complex polarizations. -/
def polarAmp (u : G) (e : Pair) (v : Fin 2 → ℂ) : Z :=
  cmul (lift u)⁻¹ (cmul (polar (body u) e) v)

/-- Normalized circular polarization. -/
def polarSection (u : G) (e : Pair) : Z :=
  polarAmp u e ![1/2, Complex.I/2]

variable {u : G} {ζ : X} {e : Pair}

lemma lift_polarAmp (hu : Good u) (e : Pair) (v : Fin 2 → ℂ) :
    cmul (lift u) (polarAmp u e v) = cmul (polar (body u) e) v := by
  rw [polarAmp, ← cmul_mul, mul_inv_mat (lift_det hu), cmul_one]

lemma screen_polarAmp (hu : Good u) (he : IsScreen (body u) ζ e) (v : Fin 2 → ℂ) :
    screenAmp u e (polarAmp u e v) = v := by
  rw [screenAmp, lift_polarAmp hu, ← cmul_mul, he.screen_polar, cmul_one]

lemma lorOK_polarAmp (hu : Good u) (he : IsScreen (body u) ζ e) (v : Fin 2 → ℂ) :
    lorOK u ζ (polarAmp u e v) := by
  rw [lorOK_lift_iff, lift_polarAmp hu, ← cmul_mul, he.lorenz_polar hu.det_ne, cmul_zero, _root_.zero_apply]

lemma polarAmp_star (u : G) (e : Pair) (v : Fin 2 → ℂ) :
    polarAmp u e (star v) = star (polarAmp u e v) := by simp [polarAmp, cmul_star]

lemma pairTT_polarAmp (hu : Good u) (he : IsScreen (body u) ζ e)
    (A : Z) (v : Fin 2 → ℂ) :
    pairTT u A (polarAmp u e v) = 2 * (screenAmp u e A ⬝ᵥ v) := by
  rw [pairTT_lift, lift_polarAmp hu, ← cmul_mul, he.dewitt_polar hu.det_ne, cmul_smul, _root_.smul_apply,
      dotProduct_smul, inv_smul_smul₀ (dvol_pos hu.det_ne).ne', screenAmp, cmul_dot (screen e)]

lemma circular_polarSection (hu : Good u) (he : IsScreen (body u) ζ e) :
    circular u ζ (polarSection u e) := by
  refine ⟨lorOK_polarAmp hu he _, ?_⟩
  rw [polarSection, pairTT_polarAmp hu he, screen_polarAmp hu he]
  simp [dotProduct, Fin.sum_univ_two]
  linear_combination Complex.I_sq / 4

lemma intensity_polarSection (hu : Good u) (he : IsScreen (body u) ζ e) :
    intensity u (polarSection u e) (polarSection u e) = 1 := by
  rw [intensity, polarSection, ← polarAmp_star, pairTT_polarAmp hu he, screen_polarAmp hu he]
  norm_num [map_ofNat, dotProduct, Fin.sum_univ_two]

lemma polarSection_cd {u : E → G} {e : E → Pair}
    (hu : ContDiffAt ℝ n u x) (he : ContDiffAt ℝ n e x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y ↦ polarSection (u y) (e y)) x := by
  unfold polarSection polarAmp
  smooth_at [cmul_cd, lift_cd, polar_cd, body_cd]
  exact lift_det h

lemma tt_screen (hu : Good u) (he : IsScreen (body u) ζ e)
    (hζ : ζ ≠ 0) (hp : quadChar (body u) ζ = 0)
    {a b : G} (ha : sC u ζ *ᵥ a = 0) (hb : sC u ζ *ᵥ b = 0) :
    a ⬝ᵥ (tt u *ᵥ b) =
      (screen e *ᵥ lift u *ᵥ a) ⬝ᵥ (screen e *ᵥ lift u *ᵥ b) := by
  rw [sC, ← mulVec_mulVec] at ha hb
  rw [tt, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, ← mv_dot,
      he.dewitt_dot hu.det_ne hζ hp ha hb, smul_eq_mul, inv_mul_cancel_left₀ (dvol_pos hu.det_ne).ne']

lemma screen_pairTT (hu : Good u) (he : IsScreen (body u) ζ e)
    (hζ : ζ ≠ 0) (hp : quadChar (body u) ζ = 0)
    {A B : Z} (ha : lorOK u ζ A) (hb : lorOK u ζ B) :
    pairTT u A B = 2 * (screenAmp u e A ⬝ᵥ screenAmp u e B) := by
  obtain ⟨har, hai⟩ := lorOK_parts_iff.mp ha
  obtain ⟨hbr, hbi⟩ := lorOK_parts_iff.mp hb
  unfold screenAmp
  apply Complex.ext
  · rw [pairTT_re, tt_screen hu he hζ hp har hbr, tt_screen hu he hζ hp hai hbi]
    rw [two_mul, two_mul, Complex.add_re]
    simp only [re_dot, reVec_cmul, imVec_cmul]
  · rw [pairTT_im, tt_screen hu he hζ hp har hbi, tt_screen hu he hζ hp hai hbr]
    rw [two_mul, two_mul, Complex.add_im]
    simp only [im_dot, reVec_cmul, imVec_cmul]

lemma screenAmp_star (u : G) (e : Pair) (A : Z) :
    screenAmp u e (star A) = star (screenAmp u e A) := by
  simp [screenAmp, cmul_star]

end Screens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
