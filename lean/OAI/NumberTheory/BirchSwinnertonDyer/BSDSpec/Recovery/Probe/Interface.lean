module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe

/-!
# DFT interface to extrapolation

Information needed from approximate logarithmic-derivative queries.
The corridor tolerance can be arbitrarily small (for volume, rank
and normalized-log applications), or arbitrarily large (for full pole
and remainder recovery).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe

open FP Filter

structure Pace (h : ℕ → ℝ) : Prop where
  upper : ∀ᶠ b : ℕ in atTop, h b ≤ (b:ℝ)^2
  lower (c : ℝ) : ∀ᶠ b : ℕ in atTop, c * Real.log b ≤ h b

structure Near (T : Target) (C : ℝ) (b : ℕ) (z : ℂ) : Prop where
  re : -C ≤ z.re
  im : |z.im| ≤ C
  norm : ‖z‖ ≤ 2 * (b:ℝ)^3
  clear : ∀ p ∈ T.poles, 1 / (b:ℝ) ≤ dist z p

def Good {α : Type} (T : Target) (C : ℝ) (θ : ℕ → α)
    (a : (ℕ × α) × Gauss → Gauss) (h : ℕ → ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ z, Near T C b z →
    ∀ q : Gauss, ‖embed q - z‖ ≤ ((2:ℝ)^(b^4))⁻¹ →
      ‖embed (a ((b, θ b), q)) - T.Q z‖ ≤ Real.exp (-h b)

def Normalized (T : Target) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = T.v 0 ∧
    ∀ᶠ z in nhds 0, (f z).re = T.v z - T.m 0 * Real.log ‖z‖

def CenterResult : Prop :=
  ∃ log : Target → ℂ → ℂ, (∀ T, Normalized T (log T)) ∧
    ∀ {α : Type} [Code α] (a : (ℕ × α) × Gauss → Gauss), F a →
      ∃ (r : ℕ × α → ℤ) (g : (ℕ × α) × Gauss → Gauss), F r ∧ F g ∧
        ∀ (T : Target) (C : ℝ) (θ : ℕ → α) (h : ℕ → ℝ),
          0 < C → Pace h → Good T C θ a h →
            ∃ (ρ : ℝ) (d : ℕ), 0 < ρ ∧
              ∀ᶠ b : ℕ in atTop, r (b, θ b) = T.A.rank ∧
                ∀ z : Gauss, ‖embed z‖ ≤ ρ →
                  ‖embed (g ((b, θ b), z)) - log T (embed z)‖ ≤
                    (b:ℝ)^d * Real.exp (-h b)

def ScanResult : Prop :=
  ∀ {α : Type} [Code α] (a : (ℕ × α) × Gauss → Gauss), F a →
    ∀ D : Disk, ∃ g : ℕ × α → Forecast, F g ∧
      ∀ (T : Target) (θ : ℕ → α) (h : ℕ → ℝ),
        Pace h → (∀ C, 0 < C → Good T C θ a h) →
          ∃ c : ℝ, 0 < c ∧
            ∀ᶠ b : ℕ in atTop, Within T D (Real.exp (-c * h b)) (g (b, θ b))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe
