module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-! # Coordinate conformal tensors -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d : ℕ}

/-- Kulkarni–Nomizu product. -/
def kulkarni (g h : Mat d) : Arr4 d :=
  fun a b i j => g a i * h b j - g a j * h b i - g b i * h a j + g b j * h a i

/-- Schouten tensor in dimension at least three. -/
def schouten (g : X d → Mat d) (x : X d) : Mat d :=
  ((d : ℝ) - 2)⁻¹ • (ric g x - (scal g x / (2 * ((d : ℝ) - 1))) • g x)

/-- Weyl tensor, indices down. -/
def weyl (g : X d → Mat d) (x : X d) : Arr4 d :=
  riem g x - kulkarni (g x) (schouten g x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
