module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Rigid
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Quad
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Calibration of lengths
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem aux {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (h : Module.finrank ℝ E = Module.finrank ℝ D)
    (f : D → ℝ) (q : AddGroupNorm D)
    (val : ∀ x, q x ^ 2 = f x)
    (scale : ∀ t : ℝ, ∀ x, q (t • x) = ‖t‖ * q x)
    (para : ∀ x y, f (x+y) + f (x-y) = 2 * (f x + f y)) :
    ∃ L : E ≃ₗ[ℝ] D, ∀ x, f (L x) = ‖x‖^2 := by
  let := q.toNormedAddCommGroup
  let : NormedSpace ℝ D := .mk fun a b => (scale a b).le
  change ∀ x, ‖x‖ ^ 2 = f x at val
  let := InnerProductSpace.ofNorm ℝ (E := D) fun x y => by
    simpa only [← sq, val] using para x y
  let e : E ≃ₗᵢ[ℝ] D :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr h)).equiv
      (stdOrthonormalBasis ℝ D) (Equiv.refl _)
  refine ⟨e.toLinearEquiv, fun x => ?_⟩
  change f (e x) = _
  rw [← val, e.norm_map]

theorem Lens.calibrate {f : E → ℝ} (l : Lens f) (h : ∀ x, f x = 0 → x = 0) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x, f (L x) = ‖x‖^2 := by
  let q : AddGroupNorm E := {
    toFun := fun x => √(f x)
    add_le' := l.subadd
    map_zero' := by rw [l.origin, Real.sqrt_zero]
    neg' := fun x => by rw [l.even]
    eq_zero_of_map_eq_zero' := fun x hx =>
      h _ ((Real.sqrt_eq_zero (l.positive x)).mp hx)
  }
  exact aux rfl f q (fun x => Real.sq_sqrt (l.positive x))
    (fun t x => by
      show √(f (t • x)) = ‖t‖ * √(f x)
      rw [l.scales, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]) l.para

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
