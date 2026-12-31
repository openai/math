module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HEligible

/-!
# Pixel: hyper erasure and splits

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Studio Filter Scale

section
variable {K : Type}

/-- Pitch-compatible times among two positive loci. -/
def Rings (f g : TimeGroup K → ℝ) (v : Place ℚ) : Prop :=
  v.period = 0 ∨ ∃ a b, 0 < f a ∧ 0 < g b ∧
    ∃ k : ℤ, a.1.toAdd - b.1.toAdd = k * v.period

end
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure VoyageAPI : Prop where
  pass {I : ℕ → Type} {i j} {p : HS I K} :
    i ≠ j → 0 ≤ p → p.Short →
    ∀ b, ∃ a c d e : HP I K,
      a ⊓ c = 0 ∧ d ⊓ e = 0 ∧ b ≤ HP.width a ∧ b ≤ HP.width c ∧
      HEligible (seam i j p) (mark i a) (mark j d) ∧
      HEligible (seam i j p) (mark i c) (mark j e)
  air {I : ℕ → Type} {i j} {p q : HS I K} :
    i ≠ j → 0 ≤ p → 0 ≤ q → p.Short → q.Short → p.Apart q →
    ∀ k, k = i ∨ k = j → ∃ t : HP I K, t.IsPin ∧
      HEligible (seam i j p) (seam i j q) (mark k t) ∧
      ∀ᶠ n in uf.f, ∀ r (x : PinPoint), (reps t n r).1 x ≠ 0 →
        Rings (reps p n r : Seam K) (reps q n r : Seam K) x.rational

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
