module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Horizon

/-!
Interface: propagation across the field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late

open Set Metric Filter
open scoped Topology

open FP

abbrev Report := (Input × Gauss) × ℕ → ℂ

def East (z : ℂ) : Prop := 2 ≤ z.re ∧ |z.im| ≤ z.re

structure Clear (T : Target) (C : ℝ) (b : ℕ) (z : ℂ) : Prop where
  re : -C ≤ z.re
  im : |z.im| ≤ C
  dist : ∀ p ∈ T.poles, 1/(2*(b:ℝ)) ≤ ‖z-p‖

def EastExists : Prop :=
  ∃ g : (Input × Gauss) × ℕ → ℂ, FC g ∧
    ∀ (T : Target) (s : ℕ → ℕ), Horizon T s →
      ∀ᶠ b in atTop, ∀ q : Gauss, East (embed q) →
        ∀ t : ℕ, start b ≤ t → t ≤ s b →
          ‖g ((T.entry b,q),t) - T.Q (embed q)‖ ≤ B (bits b t) (-128)

def CrossExists : Prop :=
  ∃ g : (Input × Gauss) × ℕ → ℂ, FC g ∧
    ∀ (T : Target) (s : ℕ → ℕ), Horizon T s → ∀ C : ℝ, 0 < C →
      ∀ᶠ b in atTop, ∀ q : Gauss, Clear T C b (embed q) →
        ∀ t : ℕ, start b ≤ t → t ≤ s b →
          ‖g ((T.entry b,q),t) - T.Q (embed q)‖ ≤ B (bits b t) (-4)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late
