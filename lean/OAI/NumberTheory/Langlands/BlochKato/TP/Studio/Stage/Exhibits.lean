module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky

/-!
# Target of the compact comparison machinery

Exhibit an album on the pertinent stage:
* explicitly evaluated at fabric slot level
* admitting color interpolation
* with finite exams, detected using firm tiles
* with sufficiently-large-S calibration to Galois lengths
  (conditional on a seed at odd primes).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage

open CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

def Exhibits (S : Stage K) :=
  ∃ B : Album S.nominal, ∃ A : Affix S.F B,
    A.Illustrated ∧ B.Sky ∧ B.Checked S.b ∧ ∀ p : ℕ, p.Prime → B.Benchmark p

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
