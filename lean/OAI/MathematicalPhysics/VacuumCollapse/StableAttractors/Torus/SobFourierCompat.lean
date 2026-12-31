module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic

/-! Additional operations and conditions for the algebra of periodic distributions. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

variable {d : ℕ}

/-- Absolute convergence of the sums defining `mulD`. No growth condition included. -/
def Compat (u v : D d) : Prop :=
  ∀ k, Summable fun l => u l * v (k-l)

/-- Analogue for triple products; used for associativity. -/
def Compat₃ (u v w : D d) : Prop :=
  ∀ k, Summable fun p : Z d × Z d => u p.1 * v p.2 * w (k-p.1-p.2)

/-- Physical translation `f(x) ↦ f(x+a)`. -/
def transD (a : X d) (u : D d) : D d :=
  fun k => wave (lat k) a * u k

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
