module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Slope law of a bundle
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {s t : ℝ}

namespace Bundle
variable (h : W.Bundle A)
include h

theorem slope_call (t : ℝ) : (W.slope A).call t = (W.D A).H t := h.fullOn.call t

theorem slope_put (t : ℝ) :
    (W.slope A).put t = (W.D A).H t - (W.d A - t * W.r A) := by
  rw [slope, h.fullOn.put, Deg.score, D_deg, W.deg_full]
  rfl

theorem slope_mass : (W.slope A).mass = W.r A := h.fullOn.mass

theorem slope_moment : (W.slope A).moment = W.d A :=
  h.fullOn.moment.trans (W.deg_full A)

theorem upper_iff :
    (W.slope A).Upper t ↔ ∀ ⦃X⦄, W.Reg A X → W.deg A X ≤ t * len X :=
  h.fullOn.upper_iff

theorem lower_iff :
    (W.slope A).Lower t ↔
      ∀ ⦃X⦄, W.Reg A X → t * (W.r A - len X) ≤ W.d A - W.deg A X := by
  rw [slope, h.fullOn.lower_iff, D_Reg, D_deg, W.deg_full]
  rfl

end Bundle

theorem Semi.upper (h : W.Semi A t) : (W.slope A).Upper t :=
  h.bundle.upper_iff.mpr fun _ => h.le

theorem Semi.lower (h : W.Semi A t) : (W.slope A).Lower t :=
  h.upper.lower (by rw [h.bundle.slope_moment, h.bundle.slope_mass, h.eq, mul_comm])

theorem Bundle.semi_iff (h : W.Bundle A) :
    W.Semi A t ↔ (W.slope A).Lower t ∧ (W.slope A).Upper t := by
  refine ⟨fun k => ⟨k.lower, k.upper⟩, fun ⟨hl,hu⟩ => ⟨h, ?_, fun hx => h.upper_iff.mp hu hx⟩⟩
  rw [← h.slope_moment, ← h.slope_mass, mul_comm]
  exact hu.moment.antisymm hl.moment

theorem Neutral.lower (h : W.Neutral A) : (W.slope A).Lower 0 := h.semi.lower

theorem Neutral.upper (h : W.Neutral A) : (W.slope A).Upper 0 := h.semi.upper

theorem Semi.slope_eq (h : W.Semi A t) :
    W.slope A = (SLaw.dirac t).scale (W.r A) := by
  rw [← h.bundle.slope_mass]
  exact SLaw.eq_dirac h.lower h.upper

theorem Neutral.slope_eq (h : W.Neutral A) :
    W.slope A = (1 : SLaw).scale (W.r A) :=
  h.semi.slope_eq

variable [W.TensorCompat]

theorem Semi.mul (h : W.Semi A s) (k : W.Semi B t) :
    W.Semi (A*B) (s+t) := by
  rw [(h.bundle.mul k.bundle).semi_iff, W.slope_mul h.bundle k.bundle]
  exact ⟨h.lower.mul k.lower, h.upper.mul k.upper⟩

theorem Neutral.mul (h : W.Neutral A) (k : W.Neutral B) : W.Neutral (A*B) := by
  rw [Neutral]
  simpa only [add_zero] using h.semi.mul k.semi

theorem neutral_one (W : Coh) [W.Metric] [W.TensorCompat] : W.Neutral 1 := by
  rw [Neutral, W.bundle_one.semi_iff, SLaw.lower_iff, SLaw.upper_iff]
  by_cases h : W.slope 1 = 0
  · simp [h]
  have e : W.slope 1 = 1 := SLaw.eq_one_of_mul _ _ h (by
    rw [← W.slope_mul W.bundle_one W.bundle_one, mul_one])
  simp [e]

end OAI.NumberTheory.BSD.RADCOM.Coh
