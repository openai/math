module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Polynomial growth of a symbol

With values of the input field in a finite dimensional space,
`Temper` for the symbol paired with `Ready` regularity for the field lets
us reason about `op` pointwise despite its oscillatory-integral origins.
“Absolute convergence” here refers to the iterated integrals
(space first), not joint integrability.

For homogeneity alone no regularity or growth conditions are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

@[expose] public section
noncomputable section

open PDO (Symb)
open Torus (br)

variable {d : ℕ}

/-- Enough for absolute convergence of the operator on sufficiently regular inputs. -/
structure Temper (m C : ℝ) (a : Symb d) : Prop where
  cont (z : X d × X d) : z.1 ≠ 0 → ContinuousAt a z
  bound (z : X d × X d) : z.1 ≠ 0 → ‖a z‖ ≤ C * br z.2 ^ m

/-- Sufficient regularity for absolute convergence and pointwise calculations. -/
def Ready (d : ℕ) (m s : ℝ) : Prop :=
  2*d + 1 + max m 0 ≤ s

/-! ## Elementary identities without growth assumptions -/

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem op_sym_congr {a b : Symb d} (f : X d → E) (e : ∀ z, z.1 ≠ 0 → a z = b z) :
    op a f = op b f := by
  funext x
  unfold op
  split
  · rfl
  · next hx => simp only [fun ξ => e (x, ξ) hx]

theorem op_smul_left (a : Symb d) (r : ℝ) (f : X d → E) :
    op (r • a) f = r • op a f := by
  funext x
  simp only [op, Pi.smul_apply]
  split
  · rw [smul_zero]
  · simp_rw [smul_mul_assoc, Complex.real_smul, Complex.re_ofReal_mul, mul_assoc r,
      mul_smul r, integral_smul]
    rw [smul_comm _ r]

theorem op_smul_right (a : Symb d) (r : ℝ) (f : X d → E) :
    op a (r • f) = r • op a f := by
  funext x
  simp only [op, Pi.smul_apply]
  split
  · rw [smul_zero]
  · simp_rw [smul_comm _ r, integral_smul]
    rw [smul_comm _ r]

theorem op_zero_left (f : X d → E) : op 0 f = 0 := by
  simpa only [zero_smul] using op_smul_left 0 0 f

theorem op_zero_right (a : Symb d) : op a (0 : X d → E) = 0 := by
  simpa only [zero_smul] using op_smul_right a 0 (0 : X d → E)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
