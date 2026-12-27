module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Coordinates

/-!
# Masks of physical bands
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2 Category BSDSpec.Timepiece.Comb

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} [R.World]

namespace Drama

variable (A : Drama R z c p n) {K : Type} (charts : K → Fob p)
variable (e : Bool ↪ Axis z) (k : Bool → K)

theorem carrier_mask (Q : Quad) (i : Bool) (a b : ℝ) :
    (A.carrier charts e k).mask Q i a b =
      A.pane (AxBlock.of e) (paints R (charts ∘ k)) (panel R (charts ∘ k) Q) i
        (a / (charts (k i)).kappa R) (b / (charts (k i)).kappa R) := by
  apply (A.carrier charts e k).read_ext
  intro m
  rw [Carrier.mask_read, frame_track, rail_part]
  exact (A.pane_read (AxBlock.of e) (paints R (charts ∘ k)) (panel R (charts ∘ k) Q)
    i _ _ m).symm

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
