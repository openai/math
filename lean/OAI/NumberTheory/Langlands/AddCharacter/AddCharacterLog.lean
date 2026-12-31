module

public import OAI.NumberTheory.Langlands.AddCharacter
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Linear logarithm of a continuous character on a real normed space

Lift through the circle covering map, as for `OAI.GroupTheory.Langlands.real_character`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddCharacter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ψ : AddCharacter E)

private lemma exists_logLinear : ∃ L : E →L[ℝ] ℝ, ∀ x, ψ x = Circle.exp (L x) := by
  obtain ⟨f,⟨h0,h⟩,-⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨ψ, ψ.continuous⟩ : C(E, Circle)) 0 0 (by simp)
  have he x : Circle.exp (f x) = ψ x := congrFun h x
  have hadd x : (fun y => f (x+y)) = (fun y => f x + f y) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0 (by simp [h0])
    ext y
    simp [Circle.exp_add, he]
  let g : E →+ ℝ := ⟨⟨f, h0⟩, fun x => congrFun (hadd x)⟩
  exact ⟨{ toFun := f
           map_add' := g.map_add
           map_smul' := map_real_smul g f.continuous
           cont := f.continuous }, fun x => (he x).symm⟩

/-- Real linear logarithm: the character is exp(i times this). -/
def logLinear : E →L[ℝ] ℝ := ψ.exists_logLinear.choose

lemma apply_circleExp (x : E) : ψ x = Circle.exp (ψ.logLinear x) :=
  ψ.exists_logLinear.choose_spec x

lemma apply_exp (x : E) : (ψ x : ℂ) = Complex.exp (Complex.I * ψ.logLinear x) := by
  rw [apply_circleExp, Circle.coe_exp, mul_comm]

lemma logLinear_eq_iff_circleExp (L : E →L[ℝ] ℝ) :
    ψ.logLinear = L ↔ ∀ x, ψ x = Circle.exp (L x) := by
  constructor
  · rintro rfl; exact ψ.apply_circleExp
  intro h
  exact DFunLike.coe_injective <| Circle.isCoveringMap_exp.eq_of_comp_eq
    ψ.logLinear.continuous L.continuous
    (funext fun x => (ψ.apply_circleExp x).symm.trans (h x)) 0 (by simp)

lemma logLinear_eq_iff (L : E →L[ℝ] ℝ) :
    ψ.logLinear = L ↔ ∀ x, (ψ x : ℂ) = Complex.exp (Complex.I * L x) := by
  rw [logLinear_eq_iff_circleExp]
  refine forall_congr' fun x => ?_
  rw [mul_comm, ← Circle.coe_exp]
  exact ⟨fun h => by rw [h], Subtype.ext⟩

@[simp] lemma logLinear_zero : ψ.logLinear = 0 ↔ ψ = 1 := by
  rw [logLinear_eq_iff_circleExp, DFunLike.ext_iff]
  simp

@[simp] lemma logLinear_one : (1 : AddCharacter E).logLinear = 0 := by simp

lemma logLinear_injective : Function.Injective (logLinear (E := E)) := by
  intro ψ φ h
  refine AddCharacter.ext fun x => ?_
  rw [ψ.apply_circleExp, φ.apply_circleExp, h]

@[simp] lemma logLinear_mul (φ : AddCharacter E) :
    (ψ*φ).logLinear = ψ.logLinear + φ.logLinear := by
  rw [logLinear_eq_iff_circleExp]
  intro x
  rw [mul_apply, add_apply, Circle.exp_add,
    ← apply_circleExp, ← apply_circleExp]

@[simp] lemma logLinear_inv : ψ⁻¹.logLinear = -ψ.logLinear := by
  rw [eq_neg_iff_add_eq_zero, ← logLinear_mul]
  simp

protected lemma contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => (ψ x : ℂ)) := by
  simp only [apply_exp]
  change ContDiff ℝ n (fun x => Complex.exp (Complex.I * Complex.ofRealCLM (ψ.logLinear x)))
  fun_prop

lemma hasDerivAt_smul (x : E) :
    HasDerivAt (fun t : ℝ => (ψ (t • x) : ℂ)) (Complex.I * ψ.logLinear x) 0 := by
  simp only [apply_exp, map_smul, smul_eq_mul, Complex.ofReal_mul]
  simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const
    (ψ.logLinear x : ℂ)).const_mul Complex.I).cexp

end OAI.NumberTheory.Langlands.AddCharacter
