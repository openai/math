module

public import OAI.Analysis.Langlands.Square
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Change of coefficients for algebraic symmetric squares
-/

public section

noncomputable section

namespace OAI.Analysis.Langlands.Square

variable {E F : Type*} [AddCommGroup E] [Module ℚ E]
  [AddCommGroup F] [Module ℝ F]

instance : Module ℚ (Square ℝ F) :=
  Module.compHom (Square ℝ F) (algebraMap ℚ ℝ)

private def algRat (f : E →+ F) : E →ₗ[ℚ] E →ₗ[ℚ] Square ℝ F := by
  letI := Module.compHom F (algebraMap ℚ ℝ)
  refine LinearMap.mk₂ ℚ (fun x y => mul ℝ (f x) (f y))
    (by intros; simp) ?_ (by intros; simp) ?_
  · intro c x y
    rw [mul_comm ℝ, map_rat_smul, map_rat_smul, mul_comm ℝ]
  · intro c x y
    rw [map_rat_smul, map_rat_smul]

/-- Map on squares covering extension of scalars ℚ → ℝ. -/
def map_rat (f : E →+ F) : Square ℚ E →ₗ[ℚ] Square ℝ F := lift (algRat f)

@[simp]
theorem map_rat_mul (f : E →+ F) (x y : E) :
    map_rat f (mul ℚ x y) = mul ℝ (f x) (f y) :=
  lift_mul (algRat f) (fun x y => mul_comm ℝ (f x) (f y)) x y

@[simp]
theorem map_rat_sq (f : E →+ F) (x : E) : map_rat f (sq ℚ x) = sq ℝ (f x) :=
  map_rat_mul ..

theorem map_rat_surjective {f : E →+ F} (hf : Function.Surjective f) :
    Function.Surjective (map_rat f) := by
  intro t
  induction t using induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | mul x y =>
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    exact ⟨_, map_rat_mul f x y⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨_, map_add _ a b⟩

end OAI.Analysis.Langlands.Square
