module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The characteristics for a scaled Hamilton–Jacobi equation

The unknown scalar height `u` will satisfy
`∂ₜu = H(t,x,u,τ ∂ₓu)`. The small scale `τ` allows the linearization
of the characteristic dynamics in the fiber `(z,p)` to be nearly block-diagonal
in the model setting.
Our contact form is `τ dz − p dx`; the section `(u, τ ∂ₓu)` is Legendrian
at fixed time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section

noncomputable section

open ContinuousLinearMap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "P" => X →L[ℝ] ℝ
local notation "Y" => ℝ × P
local notation "Z" => X × Y
local notation "Q" => ℝ × Z

variable [FiniteDimensional ℝ X]

namespace Char

/-- Identify a functional on the dual with a vector. -/
def vector (l : P →L[ℝ] ℝ) : X :=
  (Module.evalEquiv ℝ X).symm
    (l.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap)

theorem vector_eval (l : P →L[ℝ] ℝ) (p : P) :
    p (vector l) = l p :=
  Module.apply_evalEquiv_symm_apply ℝ X p.toLinearMap
    (l.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap)

def injX : X →L[ℝ] Q :=
  (inr ℝ ℝ Z).comp (inl ℝ X Y)

def injP : P →L[ℝ] Q :=
  (inr ℝ ℝ Z).comp ((inr ℝ X Y).comp (inr ℝ ℝ P))

/-- Characteristic velocity in terms of the first jet `(h,d)` of the Hamiltonian. -/
def velocity (τ : ℝ) (p : P) (h : ℝ) (d : Q →L[ℝ] ℝ) : Z :=
  (-τ • vector (d.comp injP),
   h - d (0, 0, 0, p),
   τ • d.comp injX + d (0, 0, 1, 0) • p)

omit [FiniteDimensional ℝ X] in
private lemma expand (d : Q →L[ℝ] ℝ) (x : X) (z : ℝ) (v : P) :
    d (0, x, z, v) =
      d (0, x, 0, 0) + z * d (0, 0, 1, 0) + d (0, 0, 0, v) := by
  have eq : ((0, x, z, v) : Q) =
      (0, x, 0, 0) + z • ((0, 0, 1, 0) : Q) + (0, 0, 0, v) := by
    simp
  rw [eq, map_add, map_add, map_smul, smul_eq_mul]

private lemma algebra (a b c t z u : ℝ) :
    t * (a + z * b + c) + -t * c = (t * a + b * u) + b * (t * z - u) := by
  ring

end Char

/-- The characteristic vector field
`(−τ H_p, H − p H_p, τ H_x + H_z p)`. -/
def char (τ : ℝ) (H : Q → ℝ) (q : Q) : Z :=
  Char.velocity τ q.2.2.2 (H q) (fderiv ℝ H q)

variable (τ : ℝ) (H : ℝ × X × ℝ × (X →L[ℝ] ℝ) → ℝ)

theorem char_p (q : Q) (v : P) :
    v (char τ H q).1 = -τ * fderiv ℝ H q (0, 0, 0, v) := by
  change v (-τ • Char.vector ((fderiv ℝ H q).comp Char.injP)) = _
  rw [map_smul, Char.vector_eval]
  rfl

theorem char_contact (q : Q) :
    τ * (char τ H q).2.1 = τ * H q + q.2.2.2 (char τ H q).1 := by
  rw [char_p, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  rfl

/-- Characteristic formula connecting the contact form to the Hamiltonian. -/
theorem char_identity (q : Q) (w : Z) :
    τ * fderiv ℝ H q (0, w) + w.2.2 (char τ H q).1 =
      (char τ H q).2.2 w.1 +
        fderiv ℝ H q (0, 0, 1, 0) * (τ * w.2.1 - q.2.2.2 w.1) := by
  rw [char_p, Char.expand]
  exact Char.algebra _ _ _ _ _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
