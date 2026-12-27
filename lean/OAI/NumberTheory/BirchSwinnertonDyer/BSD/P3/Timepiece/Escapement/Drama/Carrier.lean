module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Grid

/-!
# Carriers of the pair boards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2 Category BSDSpec.Timepiece.Comb

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} [R.World]

namespace Drama

variable (A : Drama R z c p n) {K : Type} (charts : K → Fob p)
variable (e : Bool ↪ Axis z) (k : Bool → K)

theorem patch_frame (Q : Quad) (j : Bool → ℤ) :
    (Q.patch (A.frame charts e k) j).coeHom =
      (A.production (AxBlock.of e) (paints R (charts ∘ k))).shutter
        (panel R (charts ∘ k) Q) j := by
  rw [Quad.patch, frame_track, rail_part, frame_track, rail_part, shutter_pair]
  rfl

/-- Cell coordinates on a physical pair board. -/
def carrier :
    Carrier (A.frame charts e k) (A.stage e (charts ∘ k)) where
  exact := by rw [frame_density]; exact A.stage_exact ..
  send Q := A.send (AxBlock.of e) (paints R (charts ∘ k)) (panel R (charts ∘ k) Q)
  read Q := A.read (AxBlock.of e) (paints R (charts ∘ k)) (panel R (charts ∘ k) Q)
  eqn h _ _ := by
    rw [patch_frame, patch_frame]
    exact Show.send_shift_read _ (panel_mono _ _ h)

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
