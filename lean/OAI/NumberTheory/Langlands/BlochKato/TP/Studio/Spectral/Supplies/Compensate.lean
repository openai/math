module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Compensates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.SpectrumAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Theorem
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.FrameTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.SampleLevel

/-!
# Compensation from zero support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


open Complex _root_.MeasureTheory ArithmeticIntersections

namespace Spectral

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  [MeasurableSpace G] [BorelSpace G]
  {M : UDual G → Measure ℝ} {P : Packets G}

theorem Supplies.compensates (h : Supplies M P) (hm : Minus.Theorem)
    (zeros : ∀ ρ : UDual G,
      (∀ g, (∀ z : AlgClosure ℚ, z^3 = 1 → GalCompact.gal _ g z = z) → ρ.ρ g = 1) →
      ∀ t ∈ (M ρ).support,
        completedRiemannZeta (1/2 + I*t) = 0 ∨ chi3.completedLFunction (1/2 + I*t) = 0) :
    P.Compensates := by
  obtain ⟨f,hf,kills⟩ := hm
  intro K hk
  apply Minus.transfer hf K
  intro p hp tr
  rw [h.kernel]
  intro ρ t ht
  by_contra ne
  have kz := kills t (zeros ρ (fun g hg => mode hp ne g (hk g hg)) _ ht)
  refine (nonconst ne (0:ℂ) ?_).2 rfl
  intro g
  unfold probe
  rcases tr g with e|e
  · rw [e]; exact kz
  · rw [e]
    simp [pick,angFT,laplace]

end Spectral

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
