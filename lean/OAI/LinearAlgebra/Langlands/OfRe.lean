module

public import OAI.LinearAlgebra.Langlands.Complexif.Norm

/-!
# Complex-linear maps into a complexification via real parts
-/

public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- Upgrade a real-linear map respecting multiplication by `I`. -/
@[expose]
def complexLinear (f : E →L[ℝ] F) (h : ∀ x, f (Complex.I • x) = Complex.I • f x) :
    E →L[ℂ] F where
  toFun := f
  cont := f.continuous
  map_add' := map_add f
  map_smul' z x := by
    simp only [RingHom.id_apply]
    rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]

namespace Complexif

/-- Lift a real-linear map into a complexification. -/
def ofRe (f : E →L[ℝ] G) : E →L[ℂ] Complexif G :=
  let g : E →L[ℝ] Complexif G :=
    { toFun := fun x => ⟨f x, -f (Complex.I • x)⟩
      map_add' := by intros; ext <;> simp [add_comm]
      map_smul' := by intros; ext <;> simp [smul_comm Complex.I]
      cont := continuous_of f.continuous (by fun_prop) }
  complexLinear g (by intro; ext <;> simp [g, smul_smul])

@[simp]
lemma ofRe_re (f : E →L[ℝ] G) (x : E) : (ofRe f x).re = f x := by rfl

@[simp]
lemma ofRe_im (f : E →L[ℝ] G) (x : E) : (ofRe f x).im = -f (Complex.I • x) := by rfl

lemma norm_ofRe (f : E →L[ℝ] G) : ‖ofRe f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  rw [← norm_op]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  rw [op_apply, ← map_smul, ofRe_re, mul_assoc, mul_comm ‖x‖, ← norm_smul]
  exact f.le_opNorm _

/-- Lift a real-linear map into a complexification, continuously. -/
def ofReL : (E →L[ℝ] G) →L[ℝ] E →L[ℂ] Complexif G :=
  let f : (E →L[ℝ] G) →ₗ[ℝ] E →L[ℂ] Complexif G :=
    { toFun := ofRe
      map_add' := by intros; ext <;> simp [add_comm]
      map_smul' := by intros; ext <;> simp }
  f.mkContinuous 1 (by intro g; rw [one_mul]; exact norm_ofRe g)

lemma ofReL_apply (f : E →L[ℝ] G) : ofReL f = ofRe f := by rfl

variable (b : E →L[ℝ] F →L[ℝ] G)

/-- Lift a balanced real-bilinear map to a complex-bilinear map. -/
def bilinearOfRe (h : ∀ x y, b (Complex.I • x) y = b x (Complex.I • y)) :
    E →L[ℂ] F →L[ℂ] Complexif G :=
  complexLinear (ofReL.comp b) (by
    intro x
    ext y <;> simp [ofReL_apply, h, smul_smul])

lemma bilinearOfRe_re (h) (x : E) (y : F) : (bilinearOfRe b h x y).re = b x y := by rfl

lemma bilinearOfRe_im (h) (x : E) (y : F) :
    (bilinearOfRe b h x y).im = -b x (Complex.I • y) := by rfl

end Complexif

end OAI.LinearAlgebra.Langlands
