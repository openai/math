module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale

/-!
# Torus norms of continuous vector fields

Represented as periodic fields on `X d`; norm via supremum of
(real) scalar projections in Fourier Sobolev space. Target intended
finite-dimensional.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

variable {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous periodic field of Sobolev regularity `s`. -/
structure Has (s : ℝ) (f : X d → E) : Prop where
  per : Per f
  cont : Continuous f
  proj (L : E →L[ℝ] ℝ) : (tor d).Has s (fcr fun x => L (f x))

/-- Torus Sobolev norm on continuous fields, by dual projections. -/
def hnorm (s : ℝ) (f : X d → E) : ℝ :=
  ⨆ L : {L : E →L[ℝ] ℝ // ‖L‖ ≤ 1}, (tor d).norm s (fcr fun x => L.val (f x))

/-- Membership and norm bound. -/
def Bd (s : ℝ) (f : X d → E) (r : ℝ) : Prop :=
  Has s f ∧ hnorm s f ≤ r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
