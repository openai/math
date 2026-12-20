module

public import OAI.NumberTheory.BSD.C03.Tiles.Wall
public import OAI.NumberTheory.BSD.C15.Drop.Ramp
import OAI.NumberTheory.BSD.C03.Tiles.Maps

/-!
# Ramp lattices

Sale lattice attached to a depth family. Its mass and sandwich inequalities.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Mixed
variable {A : AC} [A.Tensor]

def rampLat (v : A.Place) (R : ℝ) (B : A.Bundle) (g : ℝ → B.Cut) : v.Lat B :=
  v.flag B (rampFlag R g)

namespace IsRamp

variable [A.TorsionComplete] (v : A.Place)
  {R : ℝ} {B : A.Bundle} {g : ℝ → B.Cut} {w : ℚ}

theorem valid (h : IsRamp w g) (hR : 0 < R) :
    v.ValidFlag B (rampFlag R g) :=
  v.validFlag ⟨_, _, h.cap hR⟩

theorem cap_rampLat (h : IsRamp w g) (hR : 0 < R) :
    InCap 0 (R*w) (rampLat v R B g) :=
  (h.valid v hR).cap (h.cap hR)

theorem mass_rampLat (h : IsRamp w g) (hR : 0 < R) :
    (rampLat v R B g).bundle.mass = B.mass + v.n * (w * (R*w/2)) := by
  rw [← h.len_rampFlag hR]
  exact v.mass_flag (h.valid v hR)

theorem tile_le_rampLat (h : IsRamp w g) (hR : 0 < R) (d : ℝ) :
    v.tile B 0 (R*d) (g d) ≤ rampLat v R B g := by
  have e := (h.valid v hR).tile_le (h.cap hR).1 (R*d)
  rw [h.cut_rampFlag hR, mul_div_cancel_left₀ _ hR.ne'] at e
  exact e

theorem rampLat_le_tile (h : IsRamp w g) (hR : 0 < R) (d : ℝ) :
    rampLat v R B g ≤ v.tile B (R*d) (R*w) (g d) := by
  have e := (h.valid v hR).le_tile_cut (h.cap hR).2 (R*d)
  rw [h.cut_rampFlag hR, mul_div_cancel_left₀ _ hR.ne'] at e
  exact e

end IsRamp

theorem rampLat_eq (v : A.Place) (R : ℝ) (B : A.Bundle) (g : ℝ → B.Cut) :
    rampLat v R B g = v.flag B (rampFlag R g) := by unfold rampLat; exact Eq.refl _

end OAI.NumberTheory.BSD.Mixed
