module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Basic

/-!
# Playback slot types

See V.F2–3, Hc4. A frame slot (including spin), a slot lifting TT
back into the gauge + TT fiber, and a finite succession of slots recording
lower-order corrections to this lift in the localized Weyl algebra.

Store the corrections additively (Neumann iterates), not separated by
weight. The allowed support is specified explicitly, with a margin that
grows linearly with the iteration number; it needn't be minimal. The
transport system for these slots is triangular, even when different
monomials have *exactly* equal weights. We don't require a sorting
parameter at all; nor do any slot types depend on the actual rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Frame Weyl

/-- Taylor depth and number of iterations. -/
def N (θ : Turf) := θ.B ^ 2

def Allowed (θ : Turf) (k : ℕ) (m : Mono) : Prop :=
  m.depth ≤ k * (N θ + 20) ∧ ∀ r : Rates, r.Valid θ.a →
    0.25 * θ.α * k ≤ m.gain r.weight ∧ 0.01 * θ.α ^ 2 * m.depth ≤ m.gain r.weight

open Classical in
def allowed (θ : Turf) (k : ℕ) : Finset Mono :=
  (Mono.box (k * (N θ + 20))).filter (Allowed θ k)

@[simp] theorem mem_allowed (θ : Turf) (k : ℕ) (m : Mono) :
    m ∈ allowed θ k ↔ Allowed θ k m := by simp [allowed, Allowed]

abbrev CorrKey (θ : Turf) :=
  Σ k : Fin (N θ), (allowed θ (k.val + 1))

abbrev WaveSlots (θ : Turf) :=
  (Fin 4 → Fin 2 → ℝ) × (CorrKey θ → Fin 10 → Fin 2 → ℝ)

abbrev Slots (θ : Turf) := Frame.Slot θ.a × WaveSlots θ

variable {θ : Turf}

abbrev Slots.frame (s : Slots θ) : Frame.Slot θ.a := s.1
abbrev Slots.wave (s : Slots θ) : WaveSlots θ := s.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp
