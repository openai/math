module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets

/-!
# The two-point shutter

For first variation spectra, propagate at two parameter values and
propagate the divided difference at the same time. Here we fix a
step (inverse of an exponential of a cash value) to give enough
precision even where we read true derivatives.

`TierBudgets.pair u` are the two parameters and `Eye.see` reads one end
or the divided difference.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

abbrev TierBudgets.factor (p : TierBudgets) := p.bond 145000

def TierBudgets.pair (p : TierBudgets) (u : ℝ) : Bool → ℝ
  | false => u
  | true => u + p.factor⁻¹

def step {E : Type*} [Sub E] [SMul ℝ E] (p : TierBudgets) (f : Bool → E) :=
  p.factor • (f true - f false)

lemma TierBudgets.pair_true_sub (p : TierBudgets) (u : ℝ) :
    p.pair u true - u = p.factor⁻¹ :=
  add_sub_cancel_left ..

lemma TierBudgets.abs_pair_le (p : TierBudgets) {r s u : ℝ} (h : |u| ≤ r) (i : Bool)
    (le : r + 0.001 ≤ s) : |p.pair u i| ≤ s := by
  cases i
  · exact h.trans ((le_add_of_nonneg_right (by norm_num)).trans le)
  · exact (abs_add_le ..).trans
      ((add_le_add h (by rw [abs_of_pos (by payfund [])]; payfund [])).trans le)

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma step_affine (p : TierBudgets) (u : ℝ) (a b : E) :
    step p (fun i => a + p.pair u i • b) = b := by
  simp only [step, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, TierBudgets.pair]
  rw [add_sub_cancel_left, mul_inv_cancel₀ (p.pos _).ne', one_smul]

lemma step_const (p : TierBudgets) (a : E) :
    step p (fun _ => a) = 0 := by simp [step]

lemma step_sub (p : TierBudgets) (f g : Bool → E) :
    step p (fun i => f i - g i) = step p f - step p g := by
  rw [step, step, step, ← smul_sub]; congr 1; abel

lemma step_diff (p : TierBudgets) (f : Bool → E) :
    f true - f false = p.factor⁻¹ • step p f := by
  rw [step, inv_smul_smul₀ (p.pos _).ne']

lemma step_apply (p : TierBudgets) {X : Type*} (f : Bool → X → E) (x : X) :
    step p f x = step p (fun i => f i x) := rfl

end

namespace Z

/-- Steps in affine input quantities can be evaluated at two unit-range values. -/
lemma step_unit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : TierBudgets) (u : ℝ) {f : ℝ → E} (a b : E) (hf : ∀ x, f x = a + x • b) :
    step p (fun i => f (p.pair u i)) = f 1 - f 0 := by
  simp_rw [hf, step_affine, one_smul, zero_smul, add_zero, add_sub_cancel_left]

/-- Either side, or the secant. -/
inductive Eye
  | side (i : Bool)
  | sec
  deriving DecidableEq

def Eye.see {E : Type*} [Sub E] [SMul ℝ E] (eye : Eye)
    (p : TierBudgets) (f : Bool → E) : E :=
  match eye with
  | .side i => f i
  | .sec => step p f

namespace Eye

instance : Fintype Eye :=
  Fintype.ofList [.side false, .side true, .sec] (by rintro (_|_) <;> simp)

@[simp] lemma card : Fintype.card Eye = 3 := by decide

variable (i : Eye) (p : TierBudgets) {E F : Type*}

lemma see_apply [Sub E] [SMul ℝ E] {X : Type*} (f : Bool → X → E) (x : X) :
    i.see p f x = i.see p (fun b => f b x) := by cases i <;> rfl

section
variable [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

lemma see_add (f g : Bool → E) :
    i.see p (fun b => f b + g b) = i.see p f + i.see p g := by
  cases i
  · rfl
  · simp only [see, step, ← smul_add]
    congr 1
    abel

lemma see_sub (f g : Bool → E) :
    i.see p (fun b => f b - g b) = i.see p f - i.see p g := by
  cases i
  · rfl
  · exact step_sub ..

lemma see_map (f : Bool → E) {M}
    [FunLike M E F] [LinearMapClass M ℝ E F] (L : M) :
    i.see p (fun b => L (f b)) = L (i.see p f) := by
  cases i
  · rfl
  · simp only [see, step, map_smul, map_sub]

end

/-- Losing the full step factor, for errors. -/
lemma norm_see [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Bool → E} {A : ℝ} (h : ∀ b, ‖f b‖ ≤ A) :
    ‖i.see p f‖ ≤ p.factor * (A + A) := by
  cases i with
  | side b => exact (h b).trans (by payfund [(norm_nonneg _).trans (h b)])
  | sec =>
    simp only [see, step, norm_smul, Real.norm_eq_abs, abs_of_pos (p.pos _)]
    apply mul_le_mul_of_nonneg_left _ (p.pos _).le
    exact (norm_sub_le ..).trans (add_le_add (h _) (h _))

end Eye
end Z
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
