module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ancient domain; pointwise bounds

Definitions for the classification of ancient linearized solutions in the Kerr stability
argument.

An open cylinder extends infinitely to the past; upper end arbitrary. The inner radial endpoint
(edge) is a little **behind** the Schwarzschild horizon — we need not place any boundary
condition there. At the outer (null) end, we require only a rather mild bound on the rescaled
Weyl curvature variation. (This permits an energy argument for the scalar waves, with very
little asymptotics.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

set_option autoImplicit false
noncomputable section
open Set

@[expose] public section
open SmoothBranching

abbrev dom (T b : ℝ) : Set (V 4) :=
  {z | z 0 < T ∧ Kerr.x z ∈ Ioo 0 b}

lemma isOpen_dom {T b : ℝ} : IsOpen (dom T b) :=
  (isOpen_Iio.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage continuous_x)

lemma tx_mem_dom {T b t : ℝ} {y : V 3} :
    tx t y ∈ dom T b ↔ t < T ∧ (2 - rad y) ∈ Ioo 0 b := by
  change t < T ∧ Kerr.x _ ∈ _ ↔ _
  rw [x_tx]

/-- Local-in-radius bound, no derivatives. -/
def InnerBound {E : Type*} [Norm E] (T b : ℝ) (f : V 4 → E) : Prop :=
  ∀ l u : ℝ, 0 < l → u < b → ∃ C : ℝ, ∀ z ∈ dom T b, Kerr.x z ∈ Icc l u → ‖f z‖ ≤ C

/-- Bound toward null infinity. -/
def OuterBound {E : Type*} [Norm E] (T b : ℝ) (f : V 4 → E) : Prop :=
  ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ dom T b, Kerr.x z ≤ r →
    ‖f z‖ ≤ C * Kerr.x z ^ (-23/8 : ℝ)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
