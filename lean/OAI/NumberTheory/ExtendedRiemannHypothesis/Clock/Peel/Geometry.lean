module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
public import OAI.NumberTheory.Transcendence.Tensor.Price

/-!
# Geometry interface for peeling off the correction

Used to verify "Peel" (free knowledge modulo α^N) for a high digit.
The profile chosen for `h` in the paper is `10 max(ℓ,0)`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Propagation region `h` for free reading.
Here `u` is the support function of the polytope holding the letters. -/
structure PeelGeom (p : Params) (u : Plane → ℝ)
    {C : Type} (inside : C → Set Plane) (time : C → ℝ) (ends : Finset C)
    (h : Plane → ℝ) : Prop where
  nonneg (P) : 0 ≤ h P
  add (P Q) : h (P + Q) ≤ h P + h Q
  wall (P) : h P ≤ p.Z * ‖P‖
  letter (P) : h P ≤ u P
  read (i) : i ∈ ends → ∀ P ∈ inside i, P 0 ≤ h P
  /-- If a move from `src` to `dst` permits displacement ≥ a on clocks,
  the move is covered by already-free knowledge of a pad. -/
  slow (src dst) (fast : p.a ≤ time dst - time src) (P Q : Plane) :
    P ∈ inside src → P + Q ∈ inside dst → h (P + Q) ≤ max (u Q) (p.V * Q 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
