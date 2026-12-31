module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Time envelopes for the wedge solves

Think of a positive size bound that may grow into the future or be very small
in the past. No smoothness required, no absolute size bound.

* `StepEnv`: roughly nondecreasing. For inverse solves on the full wedge.
  E.g. Floquet envelopes as in ELowPlan.5; see `TimeAPI` (`StepEnv.exp`).
* `SoftEnv`: also allow some polynomial growth to the past, e.g. a factor
  `min(H, 1+|t−t₀|)` for H large. Useful for *pricing parameter derivatives*
  (see `Forward`): suffices for retarded slot estimates and gives flexibility
  for localizing in time.

Separate from `Tail.Envelope`, designed for different uses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Basic envelope conditions: positive weight, comparability at
times infinitesimally close (for the gauge). -/
structure LocalEnv (G : Gauge) (w : ℋ (ℝ → ℝ)) : Prop where
  pos : Ev (∀ t, 0 < w t)
  near {t s : ℋ ℝ} (h : ¬ G.Dom (1 : ℋ ℝ) (s - t)) : G.Dom (w s) (w t)

/-- Also assume roughly nondecreasing. -/
structure StepEnv (G : Gauge) (w : ℋ (ℝ → ℝ)) : Prop extends LocalEnv G w where
  past {t s : ℋ ℝ} (h : Ev (s ≤ t)) : G.Dom (w s) (w t)

/-- Weaker than StepEnv: roughly nondecreasing up to fixed polynomial.
Retain qualitative boundedness on past half-lines. -/
structure SoftEnv (G : Gauge) (w : ℋ (ℝ → ℝ)) : Prop extends LocalEnv G w where
  bounded : Ev (∀ t : ℝ, ∃ M : ℝ, ∀ s ≤ t, w s ≤ M)
  power : ∃ n : ℕ, ∀ {t s : ℋ ℝ}, Ev (s ≤ t) → G.Dom (w s) (w t * (1 + t - s) ^ n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
