module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound

/-!
# Parameters of the tail estimates

See also `Basic`. Orders, envelopes, shape bounds, and message profile
placement relative to barriers. The envelope may grow arbitrarily fast
towards the future (e.g., unbounded derivative of its log), and may vanish.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge

/-- Target order for remainder upgrade (compare ESlow). -/
def order (c : Source.Config) : ℝ := c.r + c.α * c.D / 1000

structure Past (I : Set ℝ) : Prop where
  open_set : IsOpen I
  lower : IsLowerSet I

/-- Shape parameters bounded at the gauge, but a *uniform* cone
condition even if the shape varies. Typically also fix the rates. -/
structure Tidy (G : Gauge) (D : ℋ Drum) : Prop where
  sturdy : ∃ c : ℝ, Ev (D.Sturdy c)
  upper : G.Dom D.upper 1
  lower : G.Dom D.lower 1
  tail : G.Dom D.tail⁻¹ 1

/-- Size by time. Roughly nondecreasing up to a specified rate. -/
structure Envelope (G : Gauge) (rate : ℝ) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) : Prop where
  nonneg : Ev (∀ t ∈ I, 0 ≤ w t)
  past {s t : ℋ ℝ} (h : Ev (s ≤ t ∧ t ∈ I)) :
    G.Dom (w s) (w t * Real.exp (rate * (t - s)))

section Profile

variable {E : Type} [Zero E]

/-- Message above lower barrier: this homogeneous inequality suffices
even for strict separation on insertion at each depth, since the barrier
has an extra negative correction (we assume the support away from angular
zero). -/
def FitsLow (D : Drum) (φ : X 3 → E) : Prop :=
  ∀ x ∈ tsupport φ, D.lower * rho D.b (X.tail x) ≤ x 0

/-- Fits comfortably between the two barrier slopes. -/
def Fits (D : Drum) (φ : X 3 → E) : Prop :=
  ∀ x ∈ tsupport φ,
    (D.lower + 1) * rho D.b (X.tail x) ≤ x 0 ∧
    x 0 ≤ (D.upper - 2) * rho D.b (X.tail x)

/-- Moderately bounded support, with inverse angular radius. -/
structure Contained (G : Gauge) (φ : ℋ (X 3 → E)) : Prop where
  bounded (x : ℋ (X 3)) (hx : Ev (x ∈ tsupport φ)) : G.Dom x 1
  off (x : ℋ (X 3)) (hx : Ev (x ∈ tsupport φ)) : G.Dom (1 : ℋ ℝ) ‖X.tail x‖

end Profile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail
