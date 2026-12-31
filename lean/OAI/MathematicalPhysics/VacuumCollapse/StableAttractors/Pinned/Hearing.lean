module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track.Tracks

/-!
# Local microlocal rules [V M]

Propagation is a *local* statement. In the transverse step the
uniformity near a crossing (not just near a clean point) is crucial.
The primal version tests a homogeneous wave vanishing near the
backward foot against a putative complementary direction arising in
duality.

Throughout, `f` is a test force in aligned coordinates (lab
components). We say the direction is `Heard` in `f` if a fast burst
at negative frequency detects it. Resolving a non-negligible test by
Fourier expansion picks up a direction both heard and in the dual
wave front.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
@[expose] public section
noncomputable section

open Focus Aug Set Filter Topology Ray
variable {c : Source.Config}

/-- The direction is heard in the test force. -/
def Heard (K : Scale) (f : ℋ Field) (x ξ : X 4) : Prop :=
  ∃ r : Burst, r.Aimed K x (-ξ) ∧ ¬ K.Negl (∫ y : X 4, r.force y ⬝ᵥ f y)

/-- Hypothesis against tracking a line through a regular point:
arbitrarily close past clean. -/
def Transverse (j : Job c) (t : ℝ) (z : Phase 3) : Prop :=
  event t z ∈ interior j.arena \ j.nodes ∧
    ∃ᶠ s in 𝓝[<] t, event s (flow j.G 0 t s z) ∈ clean j

/-- Local backward test principle, with fixed open neighborhood `U`
of solution. A burst frequency detected in a cutoff commutator forces
the foot to lie in the wave support (up to infinitesimals). -/
def Probe (K : Scale) (p : ℋ (Play c)) (U : Set (X 4)) (x ξ foot : X 4) : Prop :=
  ∀ (u f : ℋ Field) (χ : X 4 → ℝ) (O : Set (X 4)),
  Ev (COn 2 u U ∧ EqOn (forward p.alignedEqn u) 0 U) →
  (∀ y : ℋ (X 4), Ev (y ∈ U) → K.Modt (u y)) →
  O ∈ 𝓝 x → COn ⊤ χ O →
  Ev (EqOn f (forward p.alignedEqn (fun y => χ y • u y)) O) →
  Heard K f x ξ →
    ∃ y : ℋ (X 4), Cv y foot ∧ Ev (y ∈ U ∧ u y ≠ 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
