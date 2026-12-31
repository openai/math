module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsBasic

/-!
# Wave-state spaces and coefficient classes

Reference [V], A1 and A5. Pairs of Fourier distributions give a single ambient state
throughout all our domains and regularities. The velocity index is always one less than the
level.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Torus

/-- Complex Sobolev wave-state scale. -/
def Y (ι : Type) [Countable ι] : HScale (State ι) :=
  ((tor 3).pi ι).prod (((tor 3).shift (-1)).pi ι)

variable {ι : Type}

namespace State

def map (T : D 3 → D 3) (u : State ι) : State ι :=
  (T ∘ u.1, T ∘ u.2)

def EqIn (u v : State ι) (d : Set (X 3)) : Prop :=
  (∀ i, Torus.EqIn (u.1 i) (v.1 i) d) ∧ (∀ i, Torus.EqIn (u.2 i) (v.2 i) d)

def SuppIn (u : State ι) (d : Set (X 3)) : Prop :=
  u.EqIn 0 (outside d)

end State

namespace LinearEq

def wp (a : LinearEq ι) : X 4 → WP := fun x => (a x).p

variable [Fintype ι]

/-- Basic quantitative regularity and hyperbolicity. We ask for ambient C¹ of
the principal coefficients along the slab; the rest of the assumptions ignore
ambient data. -/
structure Low (a : LinearEq ι) (I : Set ℝ) (M : ℝ) : Prop where
  one : 1 ≤ M
  c1 : COn 1 a.wp {x | x 0 ∈ I}
  cont : ContinuousOn a {x | x 0 ∈ I}
  good : ∀ x, x 0 ∈ I → (a.wp x).Good
  quad : ∀ x, x 0 ∈ I → ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (a.wp x).quad ξ
  dt : ∀ x, x 0 ∈ I → ‖pd 0 a.wp x‖ ≤ M
  bd : ∀ t ∈ I, Torus.Bd 5 (slice a t) M

end LinearEq

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
