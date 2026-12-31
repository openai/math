module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Cabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Stationary charges

Translation between the two flux conventions: at standing stationary
data, with stationary load, only the bulk part of the compatibility charges
remains. This is the flux in the stationary inner problem, up to a factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false

public section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

private theorem r3 (n : KS2) : srad (SS.ring 3 n) = 3 := by
  simp [srad, SS.ring, dotProduct_smul, smul_dotProduct, n.2]
  rw [← sq, K.sqrt_sq (by norm_num)]

private theorem charge_flux {g f : Inn}
    (hg : ∀ x, srad x = 3 → StationaryAt g x) (hf : ∀ x, srad x = 3 → StationaryAt f x)
    (X : KV 4 → KV 4) (hX : ∀ x, StationaryAt X x) (T : K) :
    flux g f X T = -2 * Tip.flux g f X 3 := by
  unfold flux Tip.flux
  rw [← mul_assoc, show (-2 : K) * 3 ^ 2 = 18 * (-1) by norm_num, mul_assoc,
    neg_one_mul, ← integralZ_neg]
  congr 1
  apply integralZ_congr
  intro n _
  dsimp only
  rw [show face T n = shiftT T (SS.ring 3 n) by simp [face, shiftT, SS.ring],
    hg _ (r3 n), hf _ (r3 n), hX]
  simp [conormal, dr, shiftT, srad]

theorem timeCharge_station {g f : Inn}
    (hg : ∀ x, srad x = 3 → StationaryAt g x) (hf : ∀ x, srad x = 3 → StationaryAt f x)
    (j : Knob) (T : K) :
    timeCharge (g, fun _ => stand) (f, fun _ => j) T = -2 * Tip.flux g f (fun _ => dt) 3 := by
  rw [← charge_flux hg hf _ (fun _ _ => rfl) T]
  simp [timeCharge, pair, dTime]

theorem axisCharge_station {g f : Inn}
    (hg : ∀ x, srad x = 3 → StationaryAt g x) (hf : ∀ x, srad x = 3 → StationaryAt f x)
    (j : Knob) (T : K) :
    axisCharge (g, fun _ => stand) (f, fun _ => j) T = -2 * Tip.flux g f axis 3 := by
  rw [← charge_flux hg hf axis (fun _ _ => rfl) T]
  simp [axisCharge, pair, angular, stand]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
