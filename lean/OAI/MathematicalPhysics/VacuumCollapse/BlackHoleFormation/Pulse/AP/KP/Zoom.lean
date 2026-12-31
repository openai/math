module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Physical scaling of the linear Kerr model
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped CR

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate
open Complex (I)

lemma axial_smul (t : ℝ) (a : V 3) (u : Q) : axial (t • a) u = t * axial a u := by
  simp only [axial, dyad, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

attribute [local irreducible] n axial

/-- Under constant scaling of the physical length unit by `r`, change the mass
by `r⁻¹` and angular momentum by `r⁻²`. -/
theorem model_zoom (m : ℝ) (a : V 3) {r : ℝ} (hr : r ≠ 0) (p : Pt) :
    (model m a (p.zoom r)).zoom r = model (r⁻¹ * m) (r⁻¹ ^ 2 • a) p := by
  unfold model
  rw [axial_smul, smul_dotProduct]
  apring [inv_mul_cancel₀ hr, inv_pow r 2, inv_pow r 4]

/-! ### Reference states -/

namespace Rad

/-- Standard Minkowski connection in the zoomed units. -/
def mink : Conn :=
  .mk 0 (quad 0 (-1) 0 0) (quad 0 0 (1/2) 0) 0 (quad (1/2) 0 0 0)

def mass : Fin 5 → ℂ := fun j => if j = 2 then 1 else 0

def c₀ : Conn :=
  .mk 0 0 (quad 0 0 (-1) 0) 0 (quad (-2) 0 0 0)

def c₁ : Conn :=
  .mk (quad 1 0 0 0) 0 0 0 0

def primitive (x : ℝ) : Conn :=
  x • c₀ + (x ^ 2 / 2) • c₁

lemma model_zero_spin (m : ℝ) (p : Pt) :
    model m 0 p = .ofConn (mink + m • primitive p.w) (m • mass) := by
  have h : axial 0 p.u = 0 := by simpa using axial_smul 0 0 p.u
  rw [model, h, zero_dotProduct]
  apring

lemma model_conn (m : ℝ) (p : Pt) :
    (model m 0 p).conn = mink + m • primitive p.w :=
  congrArg State.conn (model_zero_spin m p)

lemma model_flat (p : Pt) :
    (model 0 0 p).conn = mink := by rw [model_conn, zero_smul, add_zero]

lemma model_scri_data (m : ℝ) (a : V 3) (p : Pt) (hx : p.w = 0) :
    let s := model m a p
    s.conn = mink ∧ s.psi 0 = 0 ∧ s.psi 1 = 0 ∧ s.psi 2 = m := by
  simp [model, hx, modelAt, mink, State.mk]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP
