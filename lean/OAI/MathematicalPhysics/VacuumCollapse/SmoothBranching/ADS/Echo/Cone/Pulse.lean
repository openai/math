module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ConeSound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStrip

/-!
# The first flight

Positive half-cycle of the echo pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Box

section
variable [Zoom]

def pulse (b : KESU → KC) (x : KESU) : KC :=
  ∫ᶻ s in 0..K.pi, KC.phase (-2*s) * KS3.sine s (fun q => b (x.1 - s,q)) x.2

/-- Like `Trail`, but on the full doubled cylinder instead of one half. -/
structure Band (f : K → K → K) (b : K → KESU → KC) : Prop where
  price (t₀ : K) : ∃ p : ℝ, ∀ t ∈ delta, ∀ x : KESU,
    Price 0 (x.1 - t₀) → Price p (b t x)
  arc (t₀ : K) (r : K) : r ∈ Set.Icc 0 K.pi → ∀ n : K → KS2, Arc n →
    (∀ t ∈ delta, n t ∈ kBall 18 (n 0)) →
    Arc (fun t => b t (turn (f t) (t₀, KS3.polar r (n t))))

end

/-- Echo pulse across a rephasing. -/
class RideTheory [Request] [Design] [Block] : Prop where
  ride {f b} : StepArc f → Band f b → (∀ t ∈ delta, Lifts (b t)) →
    ∀ x, Arc (fun t => pulse (b t) (turn (f t) x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone
