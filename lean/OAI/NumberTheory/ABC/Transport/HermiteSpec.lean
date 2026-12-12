module

public import OAI.NumberTheory.ABC.Transport.Defs
public import OAI.NumberTheory.ABC.Decoder.PacketStrong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hermite move on a simple-root line

Interface for `transport:hermite` in §7 of
"Witt jets, the abc conjecture, and uniform heights on marked curves."
The masks are consecutive integer nodes repeated with a uniform multiplicity.
Push them along the line by an arbitrary integer offset, at small leakage and
controlled cost.

Compared to the presentation in the paper: we use integral matrices in
each direction (not necessarily inverse to each other), by allowing a change
of input basis within the slots at each node.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter

/-- At a fixed aperture budget `σ`, for large enough `q` and any strong packet system,
we can transport between the indicated lists in both directions.
Here `m` is node count and `ν` is repetition count. -/
def Spec : Prop :=
  ∀ {s : ℕ} {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : G s ℤ) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
            (fun j => g * simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ)^3 * σ / a)

end OAI.NumberTheory.ABC.Transport.Hermite
