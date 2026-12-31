module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ScoutTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PortalTheory

/-!
# Axis and calibration check

ADS qscreen. We pass from pre-calibration accuracy, in a solve
without controls or marks, to an admissible calibrated setting for
that solve. Transversality using the regular solution implies
transversality with the screen present.

Also: stability in the regular problem, and rules for getting the
angular connection as a constant rate around a nearly vertical axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo

variable [Request] [Design] [Block] [Loom]

def getRate (A : KV 3) : K := A 2 * krad ((A 2)⁻¹ • A)

variable [Tidy]

class ForecastTheory : Prop where
  stable {q k P σ p M χ δ} :
    Enabled q k P σ p M χ → P.Signal k (life / 2) δ →
      Enabled q k P σ (p + δ) M χ

  axes_thin {q k P σ p₁ p₂ M χ} :
    Enabled q k P σ p₁ M χ → Enabled q k P σ p₂ M χ →
    (∀ θ x, Price (life / 2) (p₁ θ x - p₂ θ x)) →
      High q.width
        (getQ (centerConn (regular P.s σ p₁)) - getQ (centerConn (regular P.s σ p₂)))

  exact_rate {k A} : Axled k A → ExactPrice (lumen - (Bb + Jj)) (getRate A)

  family {X R : Type} [Reps X R] {F : Family X} {A : X → KV 3} :
    F.Valid → F.Item 0 A → (∀ x ∈ F.dom, Axled F.k (A x)) →
      F.Item 0 (getQ ∘ A) ∧ F.Item 0 (getRate ∘ A)

  calibrate {q k P σ p μ χ r b a} :
    Enabled q k P σ p (some μ) χ → Scout q r →
    Cast q k P (regular P.s σ p) b a →
    Kiosk.NearPilot q (Kiosk.here b.Q a.sound) →
    Kiosk.Inside ⟨q, r, none⟩ σ b.Q a.sound →
    Kin.SameB ftn (Kin.clean q σ.ν ftn b.Q a.sound.1 a.sound.2) 0 →
      let N : Kiosk.Panel := ⟨q, r, some μ⟩
      let c := Kiosk.here b.Q a.sound
      Kiosk.Cal N c ∧
      ReadingForecast P (regular P.s σ p) μ (Kiosk.record N c) ∧
      ∀ κ v, μ.Sync P κ → (∀ t, Price v (κ t)) →
        Price (v - Design.c 122 * k) (Kiosk.record N c κ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
