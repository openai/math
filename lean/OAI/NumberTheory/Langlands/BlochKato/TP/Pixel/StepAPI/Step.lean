module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HT
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HS

/-!
# Pixel: hyper plateau

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Studio Filter Scale

variable (K : Type) [Group K] [TopologicalSpace K]

structure StepAPI : Prop where
  step {I : ℕ → Type} {L R : HT I} {h : HB I} {δ : ℝ} :
    L ≤ R → 0 ≤ h → 0 < δ → ∃ p : HS I K, 0 ≤ p ∧ p.Short ∧
      ∀ᶠ n in uf.f, ∀ i,
        Span (reps p n i : Seam K) (reps L n i - δ) (reps R n i + δ) (reps h n i) ∧
        ∀ a : TimeGroup K, a.1.toAdd ∈ Set.Icc (reps L n i) (reps R n i) →
          (reps p n i : Seam K) a = reps h n i

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
