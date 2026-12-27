module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Sunrise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Side
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Symmetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Count

/-!
# Exact first moment
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

variable {s : Setup}

noncomputable def sea (s : Setup) : s.Ocean := by
  exact s.sunrise.rank.ocean

/-- Asymptotic including secondary term, with power saving.
`s.sea.light Φ 0` is the explicit leading coefficient; positive by
`Ocean.light_pos`. -/
theorem Panorama.asymptotic (h : s.Panorama) (Φ : Weight) {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ X : ℝ, 0 ≤ X →
      Tab (s.dawnMoment Φ X - (s.sea.light Φ 0 * (X : ℂ)^s.j + s.sea.secondaryTerm Φ))
        (C + (-1/12+ε)*X) := by
  exact s.sea.breaks Φ h.tail h.side he

theorem Panorama.days (h : s.Panorama) :
    {D : Core | (D.1 : ZMod s.M0) = s.κ ∧ s.first D.1 ≠ 0}.Infinite := by
  exact hits h.tail h.side s.sea

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
