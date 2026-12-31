module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Split

/-!
# Linear operator on a moving shell

ESlow.2. Use comoving coordinates `t,z,y₀,y₁` with depth d.
Store coefficients relative to the frame `∂t, ∂z, Y₀ := t₀∂y₀, Y₁ := t₁∂y₁`,
without differentiating scales. Here `t₀,t₁` are the parabolic scales (`tVec`).
See e.g. `WaveDef` for representing a wave operator in this format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Frame scales, at depth d. -/
def sVec (b : Cyl.Rates) (d : ℝ) : X 4 :=
  X.cons 1 (X.cons 1 (tVec b d))

/-- Operator coefficients: matrix of the scalar principal part and lower-order
coefficients (`none` for order zero). The latter enter with a **plus** sign:
`operator = principal + lower` (contrast `Wave.Coeff`). -/
abbrev ShellOp (ι : Type) :=
  Mat 4 × (Option (Fin 4) → ι → ι → ℝ)

namespace ShellOp
variable {ι : Type}

/-- Principal matrix in the comoving coordinate basis; s the frame scales. -/
def principal (a : ShellOp ι) (s : X 4) : Mat 4 :=
  fun i j ↦ s i * s j * a.1 i j

/-- Apply operator to a field, using coefficients a and scales s here. -/
def apply [Fintype ι] (a : ShellOp ι) (s : X 4) (u : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  (∑ i, ∑ j, a.principal s i j • pds [i, j] u x) + fun k ↦
    (∑ i, ∑ j, a.2 (some i) k j * s i * pd i u x j) + ∑ j, a.2 none k j * u x j

/-- Model operator `(∂t−R)∂z − A(Y,Y)` (with symmetrized mixed derivative).
Here R is the transport matrix, not a cost cap. -/
def model (A : Mat 2) (R : ι → ι → ℝ) : ShellOp ι :=
  (Fin.cons (X.cons 0 (X.cons (1/2) 0))
    (Fin.cons (X.cons (1/2) (X.cons 0 0)) (fun i ↦ X.cons 0 (X.cons 0 (-A i)))),
    fun i ↦ if i = some 1 then -R else 0)

end ShellOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
