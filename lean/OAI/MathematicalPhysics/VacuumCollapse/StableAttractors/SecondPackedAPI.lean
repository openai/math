module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI

-- internal

/-!
# Basic packing lemmas

`Veil.Packed` is the longitudinal safety-margin condition in relative
spatial coordinates. Scale invariant. In particular any profile supported
in a packed box fits above the lower barrier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

open Wedge
variable {D : Drum}

lemma Tail.fitsLow_of_packed {B : Set (X 3)} {E : Type} [Zero E] {φ : X 3 → E}
    (packed : ∀ x ∈ B, Veil.Packed D x) (hd : D.Sound) (hs : tsupport φ ⊆ B) :
    FitsLow D φ := /-impl-/
  fun x hx =>
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Weights.rho_nonneg hd.weights _)) (packed x (hs hx)).2.1

lemma Veil.Packed.scale (hd : D.Sound) {x} (hx : Veil.Packed D x) {r} (hr : 0 < r) :
    Veil.Packed D (dil D.b r x) := /-impl-/ by
  have hw : Weights D.b := hd.weights
  rcases hx with ⟨hx, hl, hu⟩
  rw [Packed, dil_first, tail_dil, hw.rho_adil hr.le, mul_left_comm _ r,
    mul_left_comm (D.upper - 2) r]
  refine ⟨hw.rho_pos.mp ?_, by gcongr, by gcongr⟩
  rw [hw.rho_adil hr.le]
  exact mul_pos hr (hw.rho_pos.mpr hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
