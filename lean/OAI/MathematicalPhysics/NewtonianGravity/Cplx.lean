module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Complexification

`Cplx E` is the canonical complexification of a real normed space `E`.
The norm of $z$ is $\sup_{|a|=1}\|\mathrm{Re}(az)\|$.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- Complexification. -/
@[ext]
structure Cplx (E : Type*) where
  re : E
  im : E

namespace Cplx

variable {E F : Type*}

@[expose] section

section
variable [AddCommGroup E]

instance : Zero (Cplx E) := ⟨⟨0, 0⟩⟩
instance : Add (Cplx E) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (Cplx E) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (Cplx E) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : SMul ℕ (Cplx E) := ⟨fun a x => ⟨a • x.re, a • x.im⟩⟩
instance : SMul ℤ (Cplx E) := ⟨fun a x => ⟨a • x.re, a • x.im⟩⟩

instance : AddCommGroup (Cplx E) :=
  fast_instance% Function.Injective.addCommGroup (fun x => (x.re, x.im))
    (fun _ _ h => Cplx.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem re_zero : (0 : Cplx E).re = 0 := rfl
@[simp] theorem im_zero : (0 : Cplx E).im = 0 := rfl
@[simp] theorem re_add (x y : Cplx E) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Cplx E) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_neg (x : Cplx E) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Cplx E) : (-x).im = -x.im := rfl
@[simp] theorem re_sub (x y : Cplx E) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : Cplx E) : (x - y).im = x.im - y.im := rfl

/-- Real inclusion. -/
def ofReal (x : E) : Cplx E := ⟨x, 0⟩

@[simp] theorem re_ofReal (x : E) : (ofReal x).re = x := rfl
@[simp] theorem im_ofReal (x : E) : (ofReal x).im = 0 := rfl

@[simp] theorem ofReal_zero : ofReal (0 : E) = 0 := rfl
@[simp] theorem ofReal_add (x y : E) : ofReal (x + y) = ofReal x + ofReal y := by
  ext <;> simp
@[simp] theorem ofReal_neg (x : E) : ofReal (-x) = -ofReal x := by ext <;> simp
@[simp] theorem ofReal_sub (x y : E) : ofReal (x - y) = ofReal x - ofReal y := by
  ext <;> simp

variable [Module ℝ E]

instance : SMul ℂ (Cplx E) :=
  ⟨fun a x => ⟨a.re • x.re - a.im • x.im, a.re • x.im + a.im • x.re⟩⟩

@[simp] theorem re_smul (a : ℂ) (x : Cplx E) :
    (a • x).re = a.re • x.re - a.im • x.im := rfl
@[simp] theorem im_smul (a : ℂ) (x : Cplx E) :
    (a • x).im = a.re • x.im + a.im • x.re := rfl

instance : Module ℂ (Cplx E) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by
    ext <;> simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im, add_smul, sub_smul,
      mul_smul, smul_add, smul_sub] <;> abel
  smul_add a x y := by
    ext <;> simp only [re_smul, im_smul, re_add, im_add, smul_add] <;> abel
  smul_zero a := by ext <;> simp
  add_smul a b x := by
    ext <;> simp only [re_smul, im_smul, Complex.add_re, Complex.add_im, add_smul,
      re_add, im_add] <;> abel
  zero_smul x := by ext <;> simp

@[simp] theorem re_real_smul (r : ℝ) (x : Cplx E) : (r • x).re = r • x.re := by
  rw [← Complex.coe_smul, re_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
@[simp] theorem im_real_smul (r : ℝ) (x : Cplx E) : (r • x).im = r • x.im := by
  rw [← Complex.coe_smul, im_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]

end
end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- $a \mapsto \mathrm{Re}(az)$ -/
def phasor : Cplx E →+ ℂ →L[ℝ] E where
  toFun z := Complex.reCLM.smulRight z.re - Complex.imCLM.smulRight z.im
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add]; abel

theorem phasor_apply (z : Cplx E) (a : ℂ) : phasor z a = (a • z).re := by rfl

theorem phasor_injective : Function.Injective (phasor (E := E)) := by
  intro x y h
  ext
  · simpa [phasor_apply] using DFunLike.congr_fun h 1
  · simpa [phasor_apply] using DFunLike.congr_fun h Complex.I

/-- Norm induced by `phasor`. -/
def induced : AddGroupNorm (Cplx E) where
  toFun z := ‖phasor z‖
  map_zero' := by simp
  neg' z := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le ..
  eq_zero_of_map_eq_zero' x h := phasor_injective (by simpa using h)

instance : NormedAddCommGroup (Cplx E) :=
  { induced.toNormedAddCommGroup with toAddCommGroup := instAddCommGroup }

theorem norm_le_iff (z : Cplx E) (r : ℝ) :
    ‖z‖ ≤ r ↔ ∀ a : ℂ, ‖(a • z).re‖ ≤ r * ‖a‖ := by
  change ‖phasor z‖ ≤ _ ↔ ∀ a, ‖phasor z a‖ ≤ _
  constructor
  · intro h a
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    have hr : 0 ≤ r := by simpa using (norm_nonneg _).trans (h 1)
    exact ContinuousLinearMap.opNorm_le_bound _ hr h

instance : NormedSpace ℂ (Cplx E) where
  norm_smul_le b z := by
    rw [norm_le_iff]
    intro a
    rw [← mul_smul, mul_comm ‖b‖, mul_assoc, mul_comm ‖b‖, ← norm_mul]
    exact (norm_le_iff _ _).mp le_rfl _

theorem norm_re_le (z : Cplx E) : ‖z.re‖ ≤ ‖z‖ := by
  simpa using (norm_le_iff z _).mp le_rfl 1

theorem norm_im_le (z : Cplx E) : ‖z.im‖ ≤ ‖z‖ := by
  simpa using (norm_le_iff z _).mp le_rfl Complex.I

@[expose] section

@[simp] theorem norm_ofReal (x : E) : ‖ofReal x‖ = ‖x‖ := by
  apply le_antisymm _ (norm_re_le _)
  rw [norm_le_iff]
  intro a
  rw [re_smul, re_ofReal, im_ofReal, smul_zero, sub_zero, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)

@[simp] theorem ofReal_smul (a : ℝ) (x : E) : ofReal (a • x) = a • ofReal x := by
  ext <;> simp

@[simp] theorem mk_eq (x y : E) :
    ofReal x + Complex.I • ofReal y = (⟨x, y⟩ : Cplx E) := by ext <;> simp

theorem norm_mk_le (x y : E) : ‖(⟨x, y⟩ : Cplx E)‖ ≤ ‖x‖ + ‖y‖ := by
  rw [← mk_eq]
  apply (norm_add_le ..).trans
  rw [norm_smul, Complex.norm_I, one_mul, norm_ofReal, norm_ofReal]

/-- Real inclusion as an isometry. -/
def ofRealLI : E →ₗᵢ[ℝ] Cplx E where
  toFun := ofReal
  map_add' := ofReal_add
  map_smul' := ofReal_smul
  norm_map' := norm_ofReal

/-- Real inclusion as a continuous linear map. -/
def ofRealL : E →L[ℝ] Cplx E := ofRealLI.toContinuousLinearMap

@[simp] theorem ofRealL_apply (x : E) : ofRealL x = ofReal x := rfl

/-- Real part. -/
def reL : Cplx E →L[ℝ] E :=
  LinearMap.mkContinuous ⟨⟨re, re_add⟩, re_real_smul⟩ 1
    (fun z => le_trans (norm_re_le z) (one_mul _).ge)

/-- Imaginary part. -/
def imL : Cplx E →L[ℝ] E :=
  LinearMap.mkContinuous ⟨⟨im, im_add⟩, im_real_smul⟩ 1
    (fun z => le_trans (norm_im_le z) (one_mul _).ge)

@[simp] theorem reL_apply (z : Cplx E) : reL z = z.re := rfl
@[simp] theorem imL_apply (z : Cplx E) : imL z = z.im := rfl

/-- Product identification as real spaces. -/
def equivProd : Cplx E ≃L[ℝ] E × E :=
  ContinuousLinearEquiv.equivOfInverse (reL.prod imL)
    (ofRealL.coprod (Complex.I • ofRealL)) (by
      intro z; rw [ContinuousLinearMap.coprod_apply]; exact mk_eq z.re z.im)
    (by
      intro z; rw [ContinuousLinearMap.coprod_apply]
      exact congrArg (fun x => (x.re, x.im)) (mk_eq z.1 z.2))

instance [CompleteSpace E] : CompleteSpace (Cplx E) :=
  (equivProd.isUniformEmbedding.isUniformInducing.completeSpace_congr
    equivProd.surjective).2 inferInstance

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Cplx E) :=
  equivProd.symm.toLinearEquiv.finiteDimensional

instance [FiniteDimensional ℝ E] : FiniteDimensional ℂ (Cplx E) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ _

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Complexification commutes with products. -/
def prodEquiv : Cplx (E × F) ≃ₗᵢ[ℂ] Cplx E × Cplx F where
  toFun z := (⟨z.re.1, z.im.1⟩, ⟨z.re.2, z.im.2⟩)
  invFun z := ⟨(z.1.re, z.2.re), (z.1.im, z.2.im)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    change ‖(_, _)‖ = ‖z‖
    rw [Prod.norm_mk]
    apply eq_of_forall_ge_iff
    intro r
    simp only [max_le_iff, norm_le_iff, Prod.norm_def, ← forall_and]
    rfl

/-- The complexification of $\mathbb{R}$ is $\mathbb{C}$. -/
def realEquiv : Cplx ℝ ≃ₗᵢ[ℂ] ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a z := by change (⟨_, _⟩ : ℂ) = a * _; apply Complex.ext <;> simp
  norm_map' z := by
    let b : ℂ := ⟨z.re, z.im⟩
    have h : b • ofReal (1 : ℝ) = z := by ext <;> simp [b]
    change ‖b‖ = ‖z‖
    rw [← h, norm_smul, norm_ofReal, norm_one, mul_one]

end
end Cplx
end OAI.MathematicalPhysics.NewtonianGravity
