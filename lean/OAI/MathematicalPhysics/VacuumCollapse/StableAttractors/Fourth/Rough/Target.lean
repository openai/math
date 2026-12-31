module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave

/-!
# Statement of the corridor estimate

It is formulated
with a derivative loss but importantly with *universal* budgets for this,
for the polynomial cost per derivative, and for required low-order duration
and vacuum accuracy. All fields are in *regular* coordinates, not optical
coordinates, both for independent variables and components.

In the accuracy assumption we need no derivative control beyond general
coarse geometry bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

abbrev Field (s : Shape) := X 4 → s.Idx → ℝ

/-- Sup derivative bounds on points of D. -/
def Upr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X 4 → V) (D : Set (X 4)) (j : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ D, ∀ w : List (Fin 4), w.length ≤ j → ‖pds w f x‖ ≤ M

/-- Smooth near and supported as required on a closed region.

Here smooth on a neighborhood is preferred to merely `COn ⊤`. -/
structure Nice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X 4 → V) (D Z : Set (X 4)) : Prop where
  smooth : ∃ S : Set (X 4), IsOpen S ∧ D ⊆ S ∧ COn ⊤ f S
  support : ∀ x ∈ D, x ∉ Z → f x = 0

namespace Corridor

variable (c : Corridor)

/-- The vacuum accuracy needed in the estimate. -/
def Accurate (k : ℝ) (N : ℕ) : Prop :=
  ∀ x ∈ c.enlarge k, ‖c.B.error (c.B.y x)‖ ≤ (k^N)⁻¹

def Equation (s : Shape) (k : ℝ) (f u : Field s) : Prop :=
  ∀ x ∈ c.output k, pds [0, 0] u x - (c.B.wave s x).acc u x = f x

def Estimate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℝ) (N : ℕ) (f u : X 4 → V) (j : ℕ) : Prop :=
  ∀ M, 0 ≤ M → Upr f c.pts (j+N) M →
    Upr u (c.output k) j (k^(N*(j+1)) * M)

end Corridor

abbrev Algorithm :=
  (s : Shape) → ℝ → Corridor → Field s → Field s

/-- Universal corridor estimate with parameter N, probes ps and
(internal) solution operator solve.

The scale should be taken sufficiently large compared with low
bounds/time length as in `Corridor.Valid`, then the vacuum and
constraint defects sufficiently small in powers.
-/
def Goal (N : ℕ) (ps : List Probe) (solve : Algorithm) : Prop :=
  ∀ (s : Shape) (k : Scale) (c : ℋ Corridor),
  Good ps N k c → Ev (c.Accurate k.val N) →
  ∀ j : ℕ, Ev (
    ∀ Z, c.Admissible k.val Z →
    ∀ f : Field s, Nice f c.pts Z →
      let u := solve s k.val c f
      Nice u (c.output k.val) Z ∧
      c.Equation s k.val f u ∧
      c.Estimate k.val N f u j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
