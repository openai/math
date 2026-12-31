module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Spin

/-!
# Deep band estimates: local version

Standard fields, on fixed deck, no growth assumption at time-infinity.
Aligned coordinates, unchanged laboratory components. We test below the
lower graph near each axis event (`Under` in Inlet), and on the germ of the
band at such events (`Deep`).

This formulates ingredients from H2 and H3 for the Jordan defect
construction (V H4).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

open Wedge ER

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Band weight, for near-axis sequences. -/
def Deep (D : Drum) (b : ℝ) (f : X 4 → E) : Prop :=
  ∀ (t : ℝ) (x : ℋ (X 4)), Cv x (D.axis t) → Ev (x ∈ D.strip ∩ D.punct) →
    ordinary.Sym ⊤ f x (D.cost x) (D.ρ x ^ b)

/-- Ambient smoothness off axis. -/
def Polite (D : Drum) (f : X 4 → E) : Prop :=
  COn ⊤ f (D.wedge ∩ D.punct)

/-- Echo pair, representing twist z. -/
def Echo (D : Drum) (L : ℝ) (z : ℂ) (f : Bool → X 4 → E) : Prop :=
  ∀ x ∈ D.wedge ∩ D.punct, ∀ i, f i (x + X.cons L 0) = spin z f i x

lemma Echo.sub {D : Drum} {L : ℝ} {z : ℂ} {u v : Bool → X 4 → E}
    (hu : Echo D L z u) (hv : Echo D L z v) :
    Echo D L z (fun i => u i - v i) := by
  intro x hx i
  simp only [Pi.sub_apply, hu x hx, hv x hx, spin_apply, spin_sub]

variable {c : Source.Config}

/-- Wave residual (local operator, in aligned coordinates). -/
def wave (s : Station c) (f : TenF) :=
  s.orbit.par.base.linF s.orbit.g (f ∘ s.orbit.psi) ∘ s.orbit.phi

/-- Gauge wave operator (local, in aligned coordinates). -/
def gauge (s : Station c) (f : VecF) :=
  s.orbit.par.base.cF s.orbit.g (f ∘ s.orbit.psi) ∘ s.orbit.phi

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
